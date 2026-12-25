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

// Checks cc_spill_register against a two-entry FIFO reference model
module cc_spill_register_properties #(
    parameter int unsigned Width = 1
) (
    input logic  clk_i,
    input logic  rst_ni,
    input logic  clr_i,
    input logic  valid_i,
    input logic  ready_o,
    input logic [Width-1:0] data_i,
    input logic  valid_o,
    input logic  ready_i,
    input logic [Width-1:0] data_o
);

    logic [1:0] cnt;
    logic [Width-1:0] q0, q1;
    logic       push, pop;

    assign push = valid_i && ready_o;
    assign pop  = valid_o && ready_i;

    always @(posedge clk_i) begin
        if (!rst_ni || clr_i) begin
            cnt <= '0;
        end else begin
            if (pop) q0 <= q1;
            if (push) begin
                if (cnt == 2'(pop)) q0 <= data_i;
                else                q1 <= data_i;
            end
            cnt <= cnt + 2'(push) - 2'(pop);
        end
    end

    always @(posedge clk_i) begin
        if (rst_ni) begin
            assert (cnt <= 2);
            assert (valid_o == (cnt != 0));
            assert (ready_o == (cnt != 2));
            if (valid_o) assert (data_o == q0);
            cover (cnt == 2);
            cover (cnt == 2 && pop);
        end
    end

endmodule : cc_spill_register_properties

bind cc_spill_register cc_spill_register_properties #(
    .Width ( $bits(data_t) )
) i_properties (.*);
