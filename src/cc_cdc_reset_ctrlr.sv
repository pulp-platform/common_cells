// Copyright 2021 ETH Zurich and University of Bologna.
//
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.
//
// Authors:
// - Manuel Eggimann <meggimann@iis.ee.ethz.ch>
// - Philippe Sauter <phsauter@iis.ee.ethz.ch> (formalization and stage cleanup)
//
// Description: CDC Clear Signaling Synchronization
// Coordinate clear and isolate sequencing between two CDC clock domains so
// one-sided reset or clear requests do not break the protected CDC protocol.
//
// Detailed Description:
// This module is mainly used internally to synchronize the clear requests
// between both sides of a CDC module. It aims to solve the problem of
// initiating a CDC clear, reset one-sidedly without running into
// reset-domain-crossing issues and breaking CDC protocol assumption.
//
// Problem Formulation:
//
// CDC implementations usually face the issue that one side of the CDC must not
// be cleared without clearing the other side. E.g. clearing the write-pointer
// without clearing the read-pointer in a gray-counting CDC FIFO results in an
// invalid fill-state an may cause spurious transactions of invalid data to be
// propagated accross the CDC. A similar effect is caused in 2-phase CDC
// implementations.
//
// A naive mitigation technique would be to reset both domains asynchronously
// with the same reset signal. This will cause intra-clock domain RDC issues
// since the asynchronous clear event (assertion of the reset signal) might
// happen close to the active edge of the CDC's periphery and thus might induce
// metastability. A better, but still flawed approach would be to naively
// synchronize assertion AND deassertion (the usual rst sync only synchronize
// deassertion) of the resets into the respective other domain. However, this
// might cause the classic issue of fast-to-slow clock domain crossing where the
// clear signal is not asserted long enough to be captured by the receiving
// side. The common mitigation strategy is to use a feedback acknowledge signal
// to handshake the reset request into the other domain. One even more peculiar
// corner case this approach might suffer is the scenario where the synchronized
// clear signal arrives at the other side of the CDC within or even worse after
// the same clock cylce that the other domain crossing signals (e.g. read/write
// pointers) are cleared. In this scenario, multiple signals change within the
// same clock cycle and due to metastability we cannot be sure, that the other
// side of the CDC sees the reset assertion before the first bits of e.g. the
// write/read pointer start to switch to their reset state. Care must also be
// taken to handle the corner cases where both sides are reset simultaneously or
// the case where one side leaves reset earlier than the other.
//
// How this Module Works
//
// Either side can start a clear with clear_i. With ClearOnAsyncReset, asserting
// rst_ni drives the local phase to ISOLATE even when the clock is stopped.
// Each side responds independently to the other side's phase. Either sequence
// can keep the CDC isolated or clear it.
//
// The initiator holds each non-idle phase until the receiver acknowledges it.
// The receiver treats the reset phase as stable. A new phase requires
// max(SyncStages, 3) matching samples before acknowledgment.
// The initiator requires two consecutive samples of both local and remote
// ISOLATE acknowledgments before clearing. POST_CLEAR keeps both sides isolated
// while the clear propagates. Release requires local IDLE and stable remote IDLE.
//
// How to Use the Module
//
// Deassert each reset synchronously to its local clock. If ClearOnAsyncReset
// is disabled, reset both sides together and use clear_i for one-sided clears.
// Drive clear_i while idle. A pulse during a local sequence is not queued.
// Stop accepting and presenting transactions when isolate_o is asserted.
// Keep isolate_ack_i high while isolated and clear_ack_i high once the local
// synchronous clear has taken effect. Overlapping sequences can extend or
// repeat clear_o without releasing isolation. Reset must isolate the local
// interface immediately, as the peer may already be clearing it.
//
// Constrain all asynchronous paths to at most the shorter clock period.
// With ClearOnAsyncReset, isolation must reach the peer before reset data can
// propagate. Use fewer stages for the controller than for the data crossing
// (e.g. two controller stages and three data stages).
//
`include "common_cells/registers.svh"

module cc_cdc_reset_ctrlr
  import cc_pkg::*;
 #(
  /// Synchronization stages for phase and acknowledgment, with a minimum of two.
  parameter int unsigned SyncStages = 2,
  /// Whether an asynchronous reset shall cause a clear
  /// request to be sent to the other side.
  parameter logic        ClearOnAsyncReset = 1'b1
)(
  // Side A (both sides are symmetric)
  input logic  a_clk_i,
  input logic  a_rst_ni,
  input logic  a_clear_i,
  output logic a_clear_o,
  input logic a_clear_ack_i,
  output logic a_isolate_o,
  input logic  a_isolate_ack_i,
  // Side B (both sides are symmetric)
  input logic  b_clk_i,
  input logic  b_rst_ni,
  input logic  b_clear_i,
  output logic b_clear_o,
  input logic  b_clear_ack_i,
  output logic b_isolate_o,
  input logic  b_isolate_ack_i
);

  (* dont_touch = "true" *)
  logic [2:0] async_b2a_ack;
  (* dont_touch = "true" *)
  cdc_clear_seq_phase_e async_a2b_next_phase;
  (* dont_touch = "true" *)
  logic [2:0] async_a2b_ack;
  (* dont_touch = "true" *)
  cdc_clear_seq_phase_e async_b2a_next_phase;

  cc_cdc_reset_ctrlr_half #(
    .SyncStages        ( SyncStages        ),
    .ClearOnAsyncReset ( ClearOnAsyncReset )
  ) i_cdc_reset_ctrlr_half_a (
    .clk_i              ( a_clk_i              ),
    .rst_ni             ( a_rst_ni             ),
    .clear_i            ( a_clear_i            ),
    .clear_o            ( a_clear_o            ),
    .clear_ack_i        ( a_clear_ack_i        ),
    .isolate_o          ( a_isolate_o          ),
    .isolate_ack_i      ( a_isolate_ack_i      ),
    (* async *) .async_next_phase_o ( async_a2b_next_phase ),
    (* async *) .async_ack_i        ( async_b2a_ack        ),
    (* async *) .async_next_phase_i ( async_b2a_next_phase ),
    (* async *) .async_ack_o        ( async_a2b_ack        )
  );

  cc_cdc_reset_ctrlr_half #(
    .SyncStages        ( SyncStages        ),
    .ClearOnAsyncReset ( ClearOnAsyncReset )
  ) i_cdc_reset_ctrlr_half_b (
    .clk_i              ( b_clk_i              ),
    .rst_ni             ( b_rst_ni             ),
    .clear_i            ( b_clear_i            ),
    .clear_o            ( b_clear_o            ),
    .clear_ack_i        ( b_clear_ack_i        ),
    .isolate_o          ( b_isolate_o          ),
    .isolate_ack_i      ( b_isolate_ack_i      ),
    (* async *) .async_next_phase_o ( async_b2a_next_phase ),
    (* async *) .async_ack_i        ( async_a2b_ack        ),
    (* async *) .async_next_phase_i ( async_a2b_next_phase ),
    (* async *) .async_ack_o        ( async_b2a_ack        )
  );
endmodule


module cc_cdc_reset_ctrlr_half
  import cc_pkg::*;
#(
  /// Synchronization stages for phase and acknowledgment, with a minimum of two.
  parameter int unsigned SyncStages = 2,
  /// Whether an asynchronous reset shall cause a clear
  /// request to be sent to the other side.
  parameter logic        ClearOnAsyncReset = 1'b1
)(
  // Synchronous side
  input logic                  clk_i,
  input logic                  rst_ni,
  input logic                  clear_i,
  output logic                 isolate_o,
  input logic                  isolate_ack_i,
  output logic                 clear_o,
  input logic                  clear_ack_i,
  // Asynchronous clear sequence
  output cdc_clear_seq_phase_e async_next_phase_o,
  input  logic [2:0]           async_ack_i,
  input  cdc_clear_seq_phase_e async_next_phase_i,
  output logic [2:0]           async_ack_o
);

  localparam int unsigned ResetSyncStages = (SyncStages > 2) ? SyncStages : 2;
  // A skewed jump from POST_CLEAR to ISOLATE can show IDLE for two samples.
  localparam int unsigned StableSamples = (ResetSyncStages > 3) ? ResetSyncStages : 3;
  localparam cdc_clear_seq_phase_e ResetPhase =
      ClearOnAsyncReset ? CDC_CLEAR_PHASE_ISOLATE : CDC_CLEAR_PHASE_IDLE;

  localparam logic [2:0] AckIsolate   = 3'b001;
  localparam logic [2:0] AckClear     = 3'b010;
  localparam logic [2:0] AckPostClear = 3'b100;

  (* dont_touch = "true", fsm_encoding = "none" *)
  cdc_clear_seq_phase_e phase_q;
  cdc_clear_seq_phase_e phase_d;
  (* dont_touch = "true" *)
  logic [2:0] ack_q;
  logic [2:0] ack_d;
  logic [$bits(cdc_clear_seq_phase_e)-1:0] remote_phase, remote_phase_q;
  logic remote_phase_stable;
  logic [2:0] remote_ack;
  logic isolate_done_d, isolate_done_q;

  for (genvar i = 0; i < $bits(remote_phase); i++) begin : gen_sync_phase
    tc_sync #(
      .Stages     ( ResetSyncStages ),
      .ResetValue ( ResetPhase[i]   )
    ) i_sync_phase (
      .clk_i,
      .rst_ni,
      .serial_i ( async_next_phase_i[i] ),
      .serial_o ( remote_phase[i]       )
    );
  end

  for (genvar i = 0; i < $bits(remote_ack); i++) begin : gen_sync_ack
    tc_sync #(
      .Stages ( ResetSyncStages )
    ) i_sync_ack (
      .clk_i,
      .rst_ni,
      .serial_i ( async_ack_i[i] ),
      .serial_o ( remote_ack[i]  )
    );
  end

  // A single stale acknowledgment can still cross on the first edge after reset.
  assign isolate_done_d = phase_q == CDC_CLEAR_PHASE_ISOLATE && isolate_ack_i &&
                          remote_ack == AckIsolate;
  `FF(isolate_done_q, isolate_done_d, 1'b0, clk_i, rst_ni)

  // Only an exact one-hot acknowledgment advances the initiator.
  always_comb begin
    phase_d = phase_q;
    unique case (phase_q)
      CDC_CLEAR_PHASE_IDLE: begin
        if (clear_i) phase_d = CDC_CLEAR_PHASE_ISOLATE;
      end
      CDC_CLEAR_PHASE_ISOLATE: begin
        if (isolate_done_q && isolate_done_d) phase_d = CDC_CLEAR_PHASE_CLEAR;
      end
      CDC_CLEAR_PHASE_CLEAR: begin
        if (clear_ack_i && remote_ack == AckClear) phase_d = CDC_CLEAR_PHASE_POST_CLEAR;
      end
      CDC_CLEAR_PHASE_POST_CLEAR: begin
        if (remote_ack == AckPostClear) phase_d = CDC_CLEAR_PHASE_IDLE;
      end
      default: phase_d = CDC_CLEAR_PHASE_ISOLATE;
    endcase
  end

  // Requiring StableSamples matching samples rejects skewed and stale phases.
  localparam int unsigned RunMax = StableSamples - 2;
  logic [$clog2(RunMax+1)-1:0] run_d, run_q;
  logic remote_phase_same;

  assign remote_phase_same = remote_phase == remote_phase_q;

  always_comb begin
    run_d = run_q;
    if (!remote_phase_same)   run_d = '0;
    else if (run_q != RunMax) run_d = run_q + 1'b1;
  end

  assign remote_phase_stable = remote_phase_same && run_q == RunMax;

  `FF(remote_phase_q, remote_phase, ResetPhase, clk_i, rst_ni)
  `FF(run_q,          run_d,        RunMax,     clk_i, rst_ni)

  always_comb begin
    ack_d = '0;
    if (remote_phase_stable) begin
      unique case (remote_phase)
        CDC_CLEAR_PHASE_ISOLATE:    if (isolate_ack_i) ack_d = AckIsolate;
        CDC_CLEAR_PHASE_CLEAR:      if (clear_ack_i)   ack_d = AckClear;
        CDC_CLEAR_PHASE_POST_CLEAR: ack_d = AckPostClear;
        default:                    ack_d = '0;
      endcase
    end
  end

  `FF(phase_q, phase_d, ResetPhase, clk_i, rst_ni)
  `FF(ack_q,   ack_d,   '0,         clk_i, rst_ni)

  assign async_next_phase_o = phase_q;
  assign async_ack_o        = ack_q;

  assign isolate_o = phase_q != CDC_CLEAR_PHASE_IDLE ||
                     !(remote_phase == CDC_CLEAR_PHASE_IDLE && remote_phase_stable);
  assign clear_o   = phase_q == CDC_CLEAR_PHASE_CLEAR || remote_phase == CDC_CLEAR_PHASE_CLEAR;

endmodule : cc_cdc_reset_ctrlr_half
