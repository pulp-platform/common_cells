// Copyright 2026 ETH Zurich and University of Bologna.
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
// - Philippe Sauter <phsauter@iis.ee.ethz.ch>
//
// Description: Composed Reset-Controller Properties
// Instantiate the bidirectional reset controller with a one-cycle local
// acknowledgement model and prove cross-domain clear/isolate sequencing.

module cc_cdc_reset_ctrlr_composed_harness #(
  parameter int unsigned  SyncStages        = 2,
  parameter logic         ClearOnAsyncReset = 1'b1,
  localparam int unsigned PhaseWidth        = $bits(cc_pkg::cdc_clear_seq_phase_e),
  localparam int unsigned Width             = PhaseWidth + 3
)(
  input wire             a_clk_i,
  input wire             a_rst_ni,
  input wire             a_clear_i,
  input wire [Width-1:0] a_delay_i,
  input wire             b_clk_i,
  input wire             b_rst_ni,
  input wire             b_clear_i,
  input wire [Width-1:0] b_delay_i
);

  logic a_rst_n, b_rst_n;

  if (ClearOnAsyncReset) begin : gen_independent_resets
    assign a_rst_n = a_rst_ni;
    assign b_rst_n = b_rst_ni;
  end else begin : gen_common_reset
    // Both sides must reset together, and each releases synchronously to its clock.
    logic [1:0] a_rst_q, b_rst_q;
    wire        common_rst_n = a_rst_ni && b_rst_ni;

    always_ff @(posedge a_clk_i, negedge common_rst_n) begin
      if (!common_rst_n) a_rst_q <= '0;
      else               a_rst_q <= {a_rst_q[0], 1'b1};
    end

    always_ff @(posedge b_clk_i, negedge common_rst_n) begin
      if (!common_rst_n) b_rst_q <= '0;
      else               b_rst_q <= {b_rst_q[0], 1'b1};
    end

    assign a_rst_n = a_rst_q[1];
    assign b_rst_n = b_rst_q[1];
  end

  logic a_clear_o;
  logic a_clear_ack_q;
  logic a_isolate_o;
  logic a_isolate_ack_q;
  logic b_clear_o;
  logic b_clear_ack_q;
  logic b_isolate_o;
  logic b_isolate_ack_q;

  logic a_seen_clear_q;
  logic b_seen_clear_q;

  logic [Width-1:0] a_tx, b_tx, a_rx, b_rx;
  logic [Width-1:0] a_prev_q = '0;
  logic [Width-1:0] b_prev_q = '0;

  // Each phase and acknowledgement bit may arrive one receiver edge late.
  always_ff @(posedge a_clk_i) begin
    a_prev_q <= b_tx;
  end

  always_ff @(posedge b_clk_i) begin
    b_prev_q <= a_tx;
  end

  assign a_rx = (a_delay_i & a_prev_q) | (~a_delay_i & b_tx);
  assign b_rx = (b_delay_i & b_prev_q) | (~b_delay_i & a_tx);

  cc_cdc_reset_ctrlr_half #(
    .SyncStages        ( SyncStages        ),
    .ClearOnAsyncReset ( ClearOnAsyncReset )
  ) i_a (
    .clk_i              ( a_clk_i                                             ),
    .rst_ni             ( a_rst_n                                             ),
    .clear_i            ( a_clear_i                                           ),
    .isolate_o          ( a_isolate_o                                         ),
    .isolate_ack_i      ( a_isolate_ack_q                                     ),
    .clear_o            ( a_clear_o                                           ),
    .clear_ack_i        ( a_clear_ack_q                                       ),
    .async_next_phase_o ( a_tx[PhaseWidth-1:0]                                ),
    .async_ack_i        ( a_rx[Width-1:PhaseWidth]                            ),
    .async_next_phase_i ( cc_pkg::cdc_clear_seq_phase_e'(a_rx[PhaseWidth-1:0]) ),
    .async_ack_o        ( a_tx[Width-1:PhaseWidth]                            )
  );

  cc_cdc_reset_ctrlr_half #(
    .SyncStages        ( SyncStages        ),
    .ClearOnAsyncReset ( ClearOnAsyncReset )
  ) i_b (
    .clk_i              ( b_clk_i                                             ),
    .rst_ni             ( b_rst_n                                             ),
    .clear_i            ( b_clear_i                                           ),
    .isolate_o          ( b_isolate_o                                         ),
    .isolate_ack_i      ( b_isolate_ack_q                                     ),
    .clear_o            ( b_clear_o                                           ),
    .clear_ack_i        ( b_clear_ack_q                                       ),
    .async_next_phase_o ( b_tx[PhaseWidth-1:0]                                ),
    .async_ack_i        ( b_rx[Width-1:PhaseWidth]                            ),
    .async_next_phase_i ( cc_pkg::cdc_clear_seq_phase_e'(b_rx[PhaseWidth-1:0]) ),
    .async_ack_o        ( b_tx[Width-1:PhaseWidth]                            )
  );

  // Local acknowledgement for side A: the connected CDC side reports
  // isolate and clear completion one A-clock cycle after the request.
  always_ff @(posedge a_clk_i, negedge a_rst_n) begin
    if (!a_rst_n) begin
      a_isolate_ack_q <= 1'b0;
      a_clear_ack_q   <= 1'b0;
    end else begin
      a_isolate_ack_q <= a_isolate_o;
      a_clear_ack_q   <= a_clear_o;
    end
  end

  // Local acknowledgement for side B mirrors side A, but is sampled on the
  // independent B clock to preserve the two-domain composition.
  always_ff @(posedge b_clk_i, negedge b_rst_n) begin
    if (!b_rst_n) begin
      b_isolate_ack_q <= 1'b0;
      b_clear_ack_q   <= 1'b0;
    end else begin
      b_isolate_ack_q <= b_isolate_o;
      b_clear_ack_q   <= b_clear_o;
    end
  end

  logic a_init_q = 1'b0;
  logic b_init_q = 1'b0;

  always_ff @(posedge a_clk_i) a_init_q <= 1'b1;
  always_ff @(posedge b_clk_i) b_init_q <= 1'b1;

  // Both clocks, clear requests and reset inputs are independent after initialization.
  always_comb begin
    if (!a_init_q) assume (!a_rst_ni);
    if (!b_init_q) assume (!b_rst_ni);
    assert (!(a_clear_o || b_clear_o) || (a_isolate_o && b_isolate_o));
  end

  // Every isolation interval must include a local clear before traffic resumes.
  always_ff @(posedge a_clk_i, negedge a_rst_n) begin
    if (!a_rst_n) begin
      a_seen_clear_q <= 1'b0;
    end else begin
      a_seen_clear_q <= a_clear_o || (a_isolate_o && a_seen_clear_q);
    end
  end

  always_ff @(posedge b_clk_i, negedge b_rst_n) begin
    if (!b_rst_n) begin
      b_seen_clear_q <= 1'b0;
    end else begin
      b_seen_clear_q <= b_clear_o || (b_isolate_o && b_seen_clear_q);
    end
  end

  always_ff @(posedge a_clk_i) begin
    if (a_isolate_ack_q && !a_isolate_o) assert (a_seen_clear_q);
    cover (a_clear_o && b_isolate_o);
  end

  always_ff @(posedge b_clk_i) begin
    if (b_isolate_ack_q && !b_isolate_o) assert (b_seen_clear_q);
    cover (b_clear_o && a_isolate_o);
  end

  cc_cdc_reset_ctrlr_progress #(
    .SyncStages ( SyncStages )
  ) i_a_progress (
    .src_clk_i ( a_clk_i              ),
    .dst_clk_i ( b_clk_i              ),
    .rst_ni    ( a_rst_n && b_rst_n   ),
    .phase_i   ( a_tx[PhaseWidth-1:0] )
  );

  cc_cdc_reset_ctrlr_progress #(
    .SyncStages ( SyncStages )
  ) i_b_progress (
    .src_clk_i ( b_clk_i              ),
    .dst_clk_i ( a_clk_i              ),
    .rst_ni    ( a_rst_n && b_rst_n   ),
    .phase_i   ( b_tx[PhaseWidth-1:0] )
  );

endmodule


module cc_cdc_reset_ctrlr_progress #(
  parameter int unsigned  SyncStages = 2,
  localparam int unsigned PhaseWidth = $bits(cc_pkg::cdc_clear_seq_phase_e)
)(
  input wire                  src_clk_i,
  input wire                  dst_clk_i,
  input wire                  rst_ni,
  input wire [PhaseWidth-1:0] phase_i
);

  localparam int unsigned StableSamples = (SyncStages > 3) ? SyncStages : 3;
  localparam int unsigned DstSamples    = SyncStages + StableSamples + 2;
  localparam int unsigned SrcSamples    = SyncStages + 3;

  logic [PhaseWidth-1:0] phase_q;
  logic [DstSamples-1:0] dst_samples_q;
  logic [SrcSamples-1:0] src_samples_q;
  logic                  watching;

  // Restart on any reset or phase change, regardless of the clock ratio.
  always_ff @(posedge src_clk_i) begin
    phase_q <= phase_i;
  end

  assign watching = rst_ni && phase_i != cc_pkg::CDC_CLEAR_PHASE_IDLE && phase_i == phase_q;

  // Allow for phase skew, synchronization, matching samples, local completion and the
  // registered ack.
  always_ff @(posedge dst_clk_i, negedge watching) begin
    if (!watching) dst_samples_q <= '0;
    else           dst_samples_q <= {dst_samples_q[DstSamples-2:0], 1'b1};
  end

  // Allow for ack skew, synchronization and two matching isolation samples.
  always_ff @(posedge src_clk_i, negedge watching) begin
    if (!watching) src_samples_q <= '0;
    else           src_samples_q <= {src_samples_q[SrcSamples-2:0], dst_samples_q[DstSamples-1]};
  end

  always_comb begin
    assert (!src_samples_q[SrcSamples-1]);
    cover (src_samples_q[SrcSamples-2]);
  end

endmodule
