def loud (d : UInt64) : UInt64 := dbgTrace "el" fun _ => d
def el (d : UInt64) : UInt64 := d
@[csimp] theorem el_eq : @el = @loud := rfl
