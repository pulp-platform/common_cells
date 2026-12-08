// Copyright 2019 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Author: Robert Balas <balasr@iis.ee.ethz.ch>

module cc_counter_properties #(
    parameter int unsigned WIDTH = 4,
    parameter bit STICKY_OVERFLOW = 1'b0
)(
    input logic             clk_i,
    input logic             rst_ni,
    input logic             clr_i, // synchronous clear
    input logic             en_i, // enable the counter
    input logic             load_i, // load a new value
    input logic             down_i, // downcount, default is up
    input logic [WIDTH-1:0] d_i,
    input logic [WIDTH-1:0] q_o,
    input logic             overflow_o
);

    localparam logic [WIDTH-1:0] One = {{WIDTH-1{1'b0}}, 1'b1};

    logic past_valid = 1'b0;
    logic count_up, count_down, wrap_up, wrap_down;

    assign count_up = en_i && !down_i && !clr_i && !load_i;
    assign count_down = en_i && down_i && !clr_i && !load_i;
    assign wrap_up = count_up && q_o == '1;
    assign wrap_down = count_down && q_o == '0;

    // Clocked immediate assertions let the open-source Slang frontend
    // elaborate the same one-cycle checks expressed using $past.
    always @(posedge clk_i) begin
        past_valid <= 1'b1;
        if (!past_valid)
            assume (!rst_ni);

        if (past_valid && rst_ni) begin
            if (!$past(rst_ni) || $past(clr_i)) begin
                assert (q_o == '0);
                assert (!overflow_o);
            end else if ($past(load_i)) begin
                assert (q_o == $past(d_i));
                assert (!overflow_o);
            end else if ($past(count_up)) begin
                assert (q_o == $past(q_o) + One);
            end else if ($past(count_down)) begin
                assert (q_o == $past(q_o) - One);
            end else begin
                assert (q_o == $past(q_o));
            end

            if ($past(rst_ni) && !$past(clr_i || load_i)) begin
                // Sticky mode latches a wrap; transient mode exposes the
                // high bit of the extended counter, which toggles on wraps.
                if (STICKY_OVERFLOW)
                    assert (overflow_o == $past(overflow_o || wrap_up || wrap_down));
                else
                    assert (overflow_o == ($past(overflow_o) ^ $past(wrap_up || wrap_down)));
            end

            if ($past(rst_ni)) begin
                cover ($past(wrap_up) && overflow_o);
                cover ($past(wrap_down) && overflow_o);
                cover ($past(clr_i && load_i && d_i != '0) && q_o == '0);
                cover ($past(load_i && !clr_i && d_i != '0) && q_o == $past(d_i));
            end
        end
    end

endmodule // cc_counter_properties

// propagate parameters from cc_counter to properties
bind cc_counter cc_counter_properties #(
    .WIDTH(Width), .STICKY_OVERFLOW(StickyOverflow)
) i_counter_properties(.*);
