// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Authors:
// - Philippe Sauter <phsauter@iis.ee.ethz.ch>

module cc_majority_vote_filter_case #(
  parameter int Window = 4,
  parameter int Threshold = Window/2 + 1
)(output bit done_o);
  timeunit 1ns;
  timeprecision 1ps;

  bit clk = 0, rst_n = 0;
  bit en, clr, sample;
  logic vote;
  always #5ns clk = ~clk;
  cc_majority_vote_filter #(.WindowLen(Window), .Threshold(Threshold)) dut (
    .clk_i(clk), .rst_ni(rst_n), .clr_i(clr), .en_i(en), .d_i(sample), .q_o(vote)
  );

  bit history [Window];
  int unsigned cursor, checks, high_checks, holds, clears;
  bit [31:0] rng = 32'h2905feed + Window + Threshold;

  task automatic check_vote();
    int count;
    count = 0;
    foreach (history[i]) if (history[i]) count++;
    if (vote !== (count >= Threshold))
      $fatal(1, "window=%0d threshold=%0d count=%0d vote=%b", Window, Threshold, count, vote);
    checks++;
    if (vote) high_checks++;
  endtask

  task automatic step(bit enable, bit clear, bit new_sample);
    @(negedge clk);
    en = enable;
    clr = clear;
    sample = new_sample;
    if (clear) #1ns check_vote();
    @(posedge clk);
    if (clear) begin
      history = '{default: 0};
      cursor = 0;
      clears++;
    end else if (enable) begin
      history[cursor] = new_sample;
      cursor = (cursor + 1) % Window;
    end else holds++;
    #1ns;
    check_vote();
  endtask

  initial begin
    done_o = 0;
    repeat (2) @(negedge clk);
    rst_n = 1;
    repeat (Window) step(1, 0, 1);
    repeat (Window) step(0, 0, 0);
    repeat (Window) step(1, 0, 0);
    repeat (Window) step(1, 0, 1);
    step(0, 1, 1); // Clear must work without enable.
    repeat (Window) step(1, 0, 1);
    step(1, 1, 1); // Clear must beat an enabled sample.
    repeat (Window) step(1, 0, 1);

    @(negedge clk);
    #2ns;
    rst_n = 0; // Mid-cycle asynchronous reset, following a fully high window.
    history = '{default: 0};
    cursor = 0;
    #1ns;
    check_vote();
    @(negedge clk);
    en = 0;
    rst_n = 1;

    for (int i = 0; i < 512; i++) begin
      rng = rng*32'd1664525 + 32'd1013904223;
      step(rng[31] || rng[30], rng[23:19] == 0, rng[16]);
    end
    if (high_checks == 0 || high_checks == checks || clears < 2 || holds < Window)
      $fatal(1, "insufficient vote scoreboard coverage");
    $display("PASS: window=%0d threshold=%0d checks=%0d high=%0d hold=%0d clear=%0d",
             Window, Threshold, checks, high_checks, holds, clears);
    done_o = 1;
  end
endmodule

module cc_majority_vote_filter_tb;
  timeunit 1ns;
  timeprecision 1ps;
  wire [3:0] done;
  cc_majority_vote_filter_case #(.Window(2), .Threshold(1)) i_any (.done_o(done[0]));
  cc_majority_vote_filter_case #(.Window(3), .Threshold(2)) i_majority (.done_o(done[1]));
  cc_majority_vote_filter_case #(.Window(4), .Threshold(3)) i_default (.done_o(done[2]));
  cc_majority_vote_filter_case #(.Window(7), .Threshold(7)) i_all (.done_o(done[3]));
  initial begin
    wait (&done);
    $finish;
  end
  initial begin
    #10us;
    $fatal(1, "cc_majority_vote_filter regression timed out");
  end
endmodule
