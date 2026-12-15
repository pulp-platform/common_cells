// Copyright 2018 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License.  You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.
//
// Author: David Schaffenrath, TU Graz
// Author: Florian Zaruba, ETH Zurich

module cc_plru_tree_case #(
  parameter int Entries = 8
)(output bit done_o);
  timeunit 1ns;
  timeprecision 1ps;

  typedef logic [Entries-1:0] vector_t;
  bit clk = 0, rst_n = 0, clr = 0;
  always #5ns clk = ~clk;
  vector_t used, victim;
  cc_plru_tree #(.Entries(Entries)) dut (
    .clk_i(clk), .rst_ni(rst_n), .clr_i(clr), .used_i(used), .plru_o(victim)
  );

  int last_touch [Entries];
  int clock_count, checks;
  vector_t touched, chosen;
  bit [31:0] rng = 32'h9abed515 + Entries;

  // At each split, descend into the half with the older most-recent access.
  // Untouched ties choose the lower half, matching the documented reset state.
  function automatic int reference_victim();
    int low, length, left_recent, right_recent;
    low = 0;
    length = Entries;
    while (length > 1) begin
      length /= 2;
      left_recent = 0;
      right_recent = 0;
      for (int i = 0; i < length; i++) begin
        if (last_touch[low+i] > left_recent) left_recent = last_touch[low+i];
        if (last_touch[low+length+i] > right_recent) right_recent = last_touch[low+length+i];
      end
      if (right_recent < left_recent) low += length;
    end
    return low;
  endfunction

  task automatic check_victim();
    int expected;
    expected = reference_victim();
    if (victim !== (vector_t'(1) << expected))
      $fatal(1, "Entries=%0d access=%b victim=%b expected index=%0d",
             Entries, used, victim, expected);
    checks++;
    chosen[expected] = 1;
  endtask

  task automatic step(int index, bit clear);
    @(negedge clk);
    used = (index < 0) ? '0 : vector_t'(1) << index;
    clr = clear;
    if (clear) #1ns check_victim();
    @(posedge clk);
    clock_count++;
    if (clear) begin
      foreach (last_touch[i]) last_touch[i] = 0;
    end else if (index >= 0) begin
      last_touch[index] = clock_count;
      touched[index] = 1;
    end
    #1ns;
    check_victim();
  endtask

  initial begin
    done_o = 0;
    used = '0;
    repeat (2) @(negedge clk);
    rst_n = 1;
    check_victim();
    for (int i = 0; i < Entries; i++) step(i, 0);
    for (int i = Entries-1; i >= 0; i--) step(i, 0);
    step(0, 1); // Synchronous clear wins over a simultaneous hit.
    for (int i = 0; i < 512; i++) begin
      rng = rng*32'd1664525 + 32'd1013904223;
      step(rng[31:29] == 0 ? -1 : int'((rng >> 16) % Entries), rng[12:8] == 0);
    end
    // Make a nonzero victim then verify a reset between edges.
    step(0, 0);
    @(negedge clk);
    #2ns;
    rst_n = 0;
    foreach (last_touch[i]) last_touch[i] = 0;
    #1ns;
    check_victim();
    if (touched !== '1 || chosen !== '1)
      $fatal(1, "Entries=%0d missed legal access or victim indices", Entries);
    $display("PASS: PLRU entries=%0d checks=%0d all_accesses_and_victims=1", Entries, checks);
    done_o = 1;
  end
endmodule

module cc_plru_tree_tb;
  timeunit 1ns;
  timeprecision 1ps;
  wire [3:0] done;
  cc_plru_tree_case #(.Entries(2)) i_two (.done_o(done[0]));
  cc_plru_tree_case #(.Entries(4)) i_four (.done_o(done[1]));
  cc_plru_tree_case #(.Entries(8)) i_eight (.done_o(done[2]));
  cc_plru_tree_case #(.Entries(16)) i_sixteen (.done_o(done[3]));

  initial begin
    wait (&done);
    $finish;
  end
  initial begin
    #10us;
    $fatal(1, "cc_plru_tree regression timed out");
  end
endmodule
