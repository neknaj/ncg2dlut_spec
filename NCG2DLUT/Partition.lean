import NCG2DLUT.Circuit

namespace NCG2DLUT

abbrev Partition (g : Size) := Cell g → Bool

namespace Partition

variable {g : Size} (p : Partition g)

abbrev Region (side : Bool) := { c : Cell g // p c = side }
abbrev LocalState (side : Bool) := Region p side → Signals
abbrev Outer (side : Bool) := { port : Port g // p port.val.1 = side }

/-- One directed crossing, indexed by the receiving cell and its incoming side. -/
structure Cut (src dst : Bool) where
  receiver : Region p dst
  dir : Direction
  sender : Region p src
  adjacent : neighbor g receiver.val dir = some sender.val

abbrev Incoming (s o : Bool) := (Outer p s → Bool) × (Cut p o s → Bool)
abbrev Outgoing (s o : Bool) := (Outer p s → Bool) × (Cut p s o → Bool)

def restrict (s : Bool) (state : State g) : LocalState p s := fun c => state c.val

variable {s o : Bool}

private theorem otherSide {x : Bool} (diff : s ≠ o) (h : x ≠ s) : x = o := by
  cases s <;> cases o <;> cases x <;> simp_all

def readSide (diff : s ≠ o) (state : LocalState p s) (input : Incoming p s o)
    (c : Region p s) (dir : Direction) : Bool :=
  match h : neighbor g c.val dir with
  | none => input.1 ⟨⟨(c.val, dir), h⟩, c.property⟩
  | some n =>
    if same : p n = s then (state ⟨n, same⟩).getLsbD dir.opposite.bit
    else input.2 ⟨c, dir, ⟨n, otherSide diff same⟩, h⟩

def regionModule (lut : Config g) (diff : s ≠ o) : Module (Incoming p s o) (Outgoing p s o) where
  State := LocalState p s
  output state :=
    (fun port => (state ⟨port.val.val.1, port.property⟩).getLsbD port.val.val.2.bit,
     fun edge => (state edge.sender).getLsbD edge.dir.opposite.bit)
  step state input c := lookup (lut c.val) (pack (readSide p diff state input c))

def wire (s o : Bool) (ext : Boundary g) (other : Outgoing p o s) : Incoming p s o :=
  (fun port => ext port.val, other.2)

def joined (lut : Config g) :=
  Module.connect (regionModule p lut (show false ≠ true by decide))
    (regionModule p lut (show true ≠ false by decide)) (wire p false true) (wire p true false)

def split (state : State g) := (restrict p false state, restrict p true state)

def project (out : Outgoing p false true × Outgoing p true false) : Boundary g :=
  fun port => match h : p port.val.1 with
    | false => out.1.1 ⟨port, h⟩
    | true => out.2.1 ⟨port, h⟩

def hideCut (m : Module (Boundary g) (Outgoing p false true × Outgoing p true false)) :
    Module (Boundary g) (Boundary g) where
  State := m.State
  output st := project p (m.output st)
  step := m.step

def reconnect (lut : Config g) := hideCut p (joined p lut)

theorem region_step (lut : Config g) (diff : s ≠ o) (state : State g) (ext : Boundary g) :
    (regionModule p lut diff).step (restrict p s state)
      (wire p s o ext ((regionModule p lut (Ne.symm diff)).output (restrict p o state))) =
    restrict p s ((circuit g lut).step state ext) := by
  funext c
  apply congrArg (lookup (lut c.val))
  apply congrArg pack
  funext dir
  unfold readSide sample
  split
  · split <;> first | rfl | grind
  · split <;> split <;> simp_all [regionModule, restrict, wire] <;> grind

theorem split_step (lut : Config g) (state : State g) (ext : Boundary g) :
    (reconnect p lut).step (split p state) ext = split p ((circuit g lut).step state ext) :=
  Prod.ext (region_step p lut (show false ≠ true by decide) state ext)
    (region_step p lut (show true ≠ false by decide) state ext)

theorem split_output (lut : Config g) (state : State g) :
    (reconnect p lut).output (split p state) = (circuit g lut).output state := by
  funext port
  unfold reconnect hideCut
  dsimp only
  unfold project
  split <;> rfl

theorem split_reconnect_equivalent (lut : Config g) (state : State g) :
    Module.TraceEquivalent (circuit g lut) (reconnect p lut) state (split p state) := by
  intro xs
  induction xs generalizing state with
  | nil => exact (split_output p lut state).symm
  | cons x xs ih =>
    have next := ih ((circuit g lut).step state x)
    rw [← split_step] at next
    exact next

/-- Replace both regions while preserving the original circuit's external trace. -/
theorem replace_regions (lut : Config g) (state : State g)
    (a : Module (Incoming p false true) (Outgoing p false true))
    (b : Module (Incoming p true false) (Outgoing p true false))
    (sa : a.State) (sb : b.State)
    (ha : Module.TraceEquivalent (regionModule p lut (show false ≠ true by decide)) a
      (restrict p false state) sa)
    (hb : Module.TraceEquivalent (regionModule p lut (show true ≠ false by decide)) b
      (restrict p true state) sb) :
    Module.TraceEquivalent (circuit g lut)
      (hideCut p (Module.connect a b (wire p false true) (wire p true false))) state (sa, sb) := by
  apply (split_reconnect_equivalent p lut state).trans
  intro xs
  exact congrArg (project p) (Module.connect_congr (wire p false true) (wire p true false) ha hb xs)

end Partition
end NCG2DLUT
