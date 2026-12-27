new_project $env(IP)_cdc -force
current_methodology $env(SPYGLASS_HOME)/GuideWare/latest/block/rtl_handoff

read_file -type sourcelist analyze.tcl
read_file -type sgdc [file dirname [info script]]/cdc/$env(IP).sgdc

set_option top $env(IP)
set_option enableSV09 yes
set_option allow_module_override yes
set_option designread_disable_flatten no
set_option nopreserve yes

# Ignore unused macro definition automatically defined by bender.
waive -rules CMD_define02 -msg "*TARGET_FLIST*"
# The reset controller acts on a phase only after matching samples, except for the clear
# it applies while isolated, and on an acknowledgment only as an exact one-hot value.
waive -rules {Ac_conv01 Ac_conv02} -msg "*i_sync_phase*"
waive -rules {Ac_conv01 Ac_conv02} -msg "*i_sync_ack*"
# The FIFO pointers cross in Gray code; multi-bit reset jumps occur only while isolated.
waive -rules {Ac_conv01 Ac_conv02} -msg "*_ptr.*gen_sync*"
# The flagged flops are data synchronizers with an asynchronous reset, not reset synchronizers.
waive -rules Reset_sync04 -msg "*i_sync*"

set result [run_goal -goal cdc/cdc_verify_struct]
set code [lindex $result 0]

exit -force $code
