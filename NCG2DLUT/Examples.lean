import NCG2DLUT.Circuit

namespace NCG2DLUT

/-- Two cells that copy their left input to their right output. -/
private def twoCells : Size := ⟨2, 1, by decide, by decide⟩

private def eastPort : Port twoCells :=
  ⟨((⟨1, by decide⟩, ⟨0, by decide⟩), .right), by decide⟩

-- A pulse on the west port at tick 0 appears at the east port at tick 2.
example :
    let m := circuit twoCells (fun _ => 0x2222222200000000)
    let output := m.trace (fun _ => 0) (fun t port => decide (t = 0 ∧ port.val.2 = .left))
    (output 0 eastPort, output 1 eastPort, output 2 eastPort, output 3 eastPort) =
      (false, false, true, false) := by decide

private def noInput : Module Empty Bool where
  State := Bool
  output := id
  step _ i := nomatch i

example : ¬ Module.TraceEquivalent noInput noInput false true := by
  intro h
  exact Bool.false_ne_true h.output

end NCG2DLUT
