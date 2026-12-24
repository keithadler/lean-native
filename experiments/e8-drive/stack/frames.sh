# bytes per call of the recursive functions: pushes + sub rsp + return address
for x in "$@"; do objdump -d --no-show-raw-insn $x | awk -v x=$(basename $x) '
 /^[0-9a-f]+ <.*>:$/{if(on)print x,name,b; on=0; name=$2; if(name ~ /<(tree_(walk|check|copy|share|own|try|undo|slow)|l_step|e2_fallback)/){on=1;b=8}}
 on&&/push /{b+=8} on&&/sub .*,%rsp/{match($0,/0x[0-9a-f]+/);b+=strtonum(substr($0,RSTART,RLENGTH))} END{if(on)print x,name,b}'; done
