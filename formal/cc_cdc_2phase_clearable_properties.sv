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
// Description: Clearable Two-Phase CDC At-Most-Once Delivery Properties
// Offer a single item and prove that resets and clears never deliver it twice.

module cc_cdc_2phase_clearable_at_most_once_harness #(
  parameter int unsigned SyncStages        = 3,
  parameter bit          ClearOnAsyncReset = 1'b1
)(
  input wire src_clk_i,
  input wire src_async_rst_ni,
  input wire src_clear_i,
  input wire dst_clk_i,
  input wire dst_async_rst_ni,
  input wire dst_clear_i
);

  logic src_init_q = 1'b0;
  logic dst_init_q = 1'b0;

  always_ff @(posedge src_clk_i) src_init_q <= 1'b1;
  always_ff @(posedge dst_clk_i) dst_init_q <= 1'b1;

  always_comb begin
    if (!src_init_q) assume (!src_async_rst_ni);
    if (!dst_init_q) assume (!dst_async_rst_ni);
  end

  // Without ClearOnAsyncReset, both sides must reset together.
  logic src_rst_n, dst_rst_n;

  assign src_rst_n = src_async_rst_ni && (ClearOnAsyncReset || dst_async_rst_ni);
  assign dst_rst_n = dst_async_rst_ni && (ClearOnAsyncReset || src_async_rst_ni);

  // Integrations release each reset synchronously to its clock.
  logic [1:0] src_rst_q, dst_rst_q;

  always_ff @(posedge src_clk_i, negedge src_rst_n) begin
    if (!src_rst_n) src_rst_q <= '0;
    else            src_rst_q <= {src_rst_q[0], 1'b1};
  end

  always_ff @(posedge dst_clk_i, negedge dst_rst_n) begin
    if (!dst_rst_n) dst_rst_q <= '0;
    else            dst_rst_q <= {dst_rst_q[0], 1'b1};
  end

  logic src_ready, dst_valid;
  logic src_sent_q     = 1'b0;
  logic dst_received_q = 1'b0;

  cc_cdc_2phase_clearable #(
    .SyncStages        ( SyncStages        ),
    .ClearOnAsyncReset ( ClearOnAsyncReset )
  ) i_dut (
    .src_rst_ni          ( src_rst_q[1] ),
    .src_clk_i,
    .src_clear_i,
    .src_clear_pending_o (              ),
    .src_data_i          ( 1'b1         ),
    .src_valid_i         ( !src_sent_q  ),
    .src_ready_o         ( src_ready    ),
    .dst_rst_ni          ( dst_rst_q[1] ),
    .dst_clk_i,
    .dst_clear_i,
    .dst_clear_pending_o (              ),
    .dst_data_o          (              ),
    .dst_valid_o         ( dst_valid    ),
    .dst_ready_i         ( 1'b1         )
  );

  always_ff @(posedge src_clk_i) begin
    if (src_rst_q[1] && !src_sent_q && src_ready) src_sent_q <= 1'b1;
  end

  always_ff @(posedge dst_clk_i) begin
    if (dst_rst_q[1] && dst_valid) begin
      assert (src_sent_q && !dst_received_q);
      dst_received_q <= 1'b1;
    end
    cover (dst_received_q);
  end

endmodule
