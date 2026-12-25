// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Author: Rishit Kulkarni

// Elaboration harness for the cc_spill_register proof
module cc_spill_register_formal (
    input logic       clk_i,
    input logic       rst_ni,
    input logic       clr_i,
    input logic       valid_i,
    input logic       ready_i,
    input logic [7:0] data_i
);

    typedef logic [7:0] data_t;

    logic  ready_o, valid_o;
    data_t data_o;

    cc_spill_register #(.data_t(data_t)) i_dut (.*);

    // apply reset in the first cycle only
    logic f_past_valid = 1'b0;
    always @(posedge clk_i) f_past_valid <= 1'b1;
    always @* assume (rst_ni == f_past_valid);

endmodule : cc_spill_register_formal
