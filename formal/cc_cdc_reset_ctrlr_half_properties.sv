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
// Description: Reset-Controller Half Properties
// Prove the local clear/isolate FSM contract of one reset-controller half,
// including phase decode, output consistency, and initiator state transitions.

module cc_cdc_reset_ctrlr_half_properties
  import cc_pkg::*;
#(
  parameter int unsigned SYNC_STAGES          = 2,
  parameter logic        CLEAR_ON_ASYNC_RESET = 1'b1
)(
  input wire       clk_i,
  input wire       rst_ni,
  input wire       clear_i,
  input wire       isolate_o,
  input wire       isolate_ack_i,
  input wire       clear_o,
  input wire       clear_ack_i,
  input wire [1:0] async_next_phase_o,
  input wire [2:0] async_ack_o,
  input wire [1:0] remote_phase,
  input wire [2:0] remote_ack
);

  localparam logic [2:0] AckIsolate   = 3'b001;
  localparam logic [2:0] AckClear     = 3'b010;
  localparam logic [2:0] AckPostClear = 3'b100;
  // The receiver acknowledges a phase after this many matching samples.
  localparam int unsigned StableSamples = (SYNC_STAGES > 3) ? SYNC_STAGES : 3;

  logic init_q = 1'b0;
  logic past_valid_q;
  logic isolate_seen_q;
  logic [1:0] previous_phase_q;
  // Length of the run of equal samples that ends with previous_phase_q.
  logic [$clog2(StableSamples+1)-1:0] run_length_q;
  logic remote_stable;

  assign remote_stable = remote_phase == previous_phase_q && run_length_q + 1 >= StableSamples;

  always_ff @(posedge clk_i) begin
    init_q <= 1'b1;
  end

  // A reset between local edges invalidates the previous sample.
  always_ff @(posedge clk_i, negedge rst_ni) begin
    if (!rst_ni) begin
      past_valid_q     <= 1'b0;
      isolate_seen_q   <= 1'b0;
      previous_phase_q <= CLEAR_ON_ASYNC_RESET ? CDC_CLEAR_PHASE_ISOLATE : CDC_CLEAR_PHASE_IDLE;
      run_length_q     <= StableSamples;
    end else begin
      past_valid_q     <= 1'b1;
      isolate_seen_q   <= async_next_phase_o == CDC_CLEAR_PHASE_ISOLATE &&
                          isolate_ack_i && remote_ack == AckIsolate;
      previous_phase_q <= remote_phase;
      if (remote_phase != previous_phase_q)  run_length_q <= 1;
      else if (run_length_q < StableSamples) run_length_q <= run_length_q + 1;
    end
  end

  always_comb begin
    if (!init_q) assume (!rst_ni);
    if (!rst_ni) begin
      assert (async_next_phase_o == (CLEAR_ON_ASYNC_RESET ? CDC_CLEAR_PHASE_ISOLATE :
                                                         CDC_CLEAR_PHASE_IDLE));
      assert (async_ack_o == '0);
      assert (isolate_o == CLEAR_ON_ASYNC_RESET);
      assert (!clear_o);
    end

    assert (async_next_phase_o inside {CDC_CLEAR_PHASE_ISOLATE,
                                       CDC_CLEAR_PHASE_CLEAR, CDC_CLEAR_PHASE_POST_CLEAR,
                                       CDC_CLEAR_PHASE_IDLE});
    assert ($onehot0(async_ack_o));
    assert (isolate_o == (async_next_phase_o != CDC_CLEAR_PHASE_IDLE ||
                          !(remote_phase == CDC_CLEAR_PHASE_IDLE && remote_stable)));
    assert (clear_o == (async_next_phase_o == CDC_CLEAR_PHASE_CLEAR ||
                        remote_phase == CDC_CLEAR_PHASE_CLEAR));
    assert (!clear_o || isolate_o);
  end

  always_ff @(posedge clk_i) begin
    if (rst_ni && past_valid_q) begin
      // Ignore a transient or stale code even if it matches an active phase.
      if (!$past(remote_stable)) begin
        assert (async_ack_o == '0);
      end else begin
        case ($past(remote_phase))
          CDC_CLEAR_PHASE_ISOLATE: assert (async_ack_o == ($past(isolate_ack_i) ? AckIsolate : '0));
          CDC_CLEAR_PHASE_CLEAR: assert (async_ack_o == ($past(clear_ack_i) ? AckClear : '0));
          CDC_CLEAR_PHASE_POST_CLEAR: assert (async_ack_o == AckPostClear);
          default: assert (async_ack_o == '0);
        endcase
      end

      case ($past(async_next_phase_o))
        CDC_CLEAR_PHASE_IDLE: begin
          assert (async_next_phase_o == ($past(clear_i) ? CDC_CLEAR_PHASE_ISOLATE :
                                                         CDC_CLEAR_PHASE_IDLE));
        end
        CDC_CLEAR_PHASE_ISOLATE: begin
          assert (async_next_phase_o == ($past(isolate_seen_q && isolate_ack_i &&
                                               remote_ack == AckIsolate) ?
                                         CDC_CLEAR_PHASE_CLEAR : CDC_CLEAR_PHASE_ISOLATE));
        end
        CDC_CLEAR_PHASE_CLEAR: begin
          assert (async_next_phase_o == ($past(clear_ack_i && remote_ack == AckClear) ?
                                         CDC_CLEAR_PHASE_POST_CLEAR : CDC_CLEAR_PHASE_CLEAR));
        end
        CDC_CLEAR_PHASE_POST_CLEAR: begin
          assert (async_next_phase_o == ($past(remote_ack == AckPostClear) ?
                                         CDC_CLEAR_PHASE_IDLE : CDC_CLEAR_PHASE_POST_CLEAR));
        end
        default: assert (1'b0);
      endcase
    end

    cover (rst_ni && async_next_phase_o == CDC_CLEAR_PHASE_CLEAR);
    cover (rst_ni && async_next_phase_o == CDC_CLEAR_PHASE_POST_CLEAR);
    cover (rst_ni && remote_phase == CDC_CLEAR_PHASE_CLEAR);
  end

endmodule


bind cc_cdc_reset_ctrlr_half cc_cdc_reset_ctrlr_half_properties #(
  .SYNC_STAGES(SyncStages),
  .CLEAR_ON_ASYNC_RESET(ClearOnAsyncReset)
) i_cc_cdc_reset_ctrlr_half_properties (
  .clk_i,
  .rst_ni,
  .clear_i,
  .isolate_o,
  .isolate_ack_i,
  .clear_o,
  .clear_ack_i,
  .async_next_phase_o,
  .async_ack_o,
  .remote_phase,
  .remote_ack
);
