import Std

namespace NCG2DLUT

inductive Direction where
  | up | right | down | left
  deriving DecidableEq

def Direction.bit : Direction → Nat
  | .up => 0
  | .right => 1
  | .down => 2
  | .left => 3

def Direction.opposite : Direction → Direction
  | .up => .down
  | .right => .left
  | .down => .up
  | .left => .right

abbrev Signals := BitVec 4
abbrev LUT := BitVec 64

def pack (input : Direction → Bool) : Signals :=
  BitVec.ofNat 4 (input .up).toNat |||
    (BitVec.ofNat 4 (input .right).toNat <<< 1) |||
    (BitVec.ofNat 4 (input .down).toNat <<< 2) |||
    (BitVec.ofNat 4 (input .left).toNat <<< 3)

theorem pack_bit (input : Direction → Bool) (dir : Direction) :
    (pack input).getLsbD dir.bit = input dir := by
  unfold pack
  cases dir <;>
    generalize input .up = up, input .right = right, input .down = down, input .left = left <;>
    cases up <;> cases right <;> cases down <;> cases left <;> rfl

def lookup (lut : LUT) (input : Signals) : Signals :=
  (lut >>> (4 * input.toNat)).setWidth 4

theorem lookup_bit (lut : LUT) (input : Signals) (dir : Direction) :
    (lookup lut input).getLsbD dir.bit = lut.getLsbD (4 * input.toNat + dir.bit) := by
  cases dir <;> simp [lookup, Direction.bit]

/-- A synchronous module. Output at time t is read from its state at time t. -/
structure Module (Input Output : Type) where
  State : Type
  output : State → Output
  step : State → Input → State

namespace Module

variable {Input Output : Type}

def stateAt (m : Module Input Output) (initial : m.State) (input : Nat → Input) :
    Nat → m.State
  | 0 => initial
  | t + 1 => m.step (m.stateAt initial input t) (input t)

def trace (m : Module Input Output) (initial : m.State) (input : Nat → Input) :
    Nat → Output :=
  fun t => m.output (m.stateAt initial input t)

def TraceEquivalent (a b : Module Input Output) (sa : a.State) (sb : b.State) : Prop :=
  ∀ (input : Nat → Input) (t : Nat), a.trace sa input t = b.trace sb input t

private def prepend (first : Input) (rest : Nat → Input) : Nat → Input
  | 0 => first
  | t + 1 => rest t

private theorem stateAt_prepend (m : Module Input Output) (s : m.State)
    (first : Input) (rest : Nat → Input) (t : Nat) :
    m.stateAt s (prepend first rest) (t + 1) = m.stateAt (m.step s first) rest t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change m.step (m.stateAt s (prepend first rest) (t + 1)) (rest t) =
      m.step (m.stateAt (m.step s first) rest t) (rest t)
    rw [ih]

theorem TraceEquivalent.step {a b : Module Input Output} {sa : a.State} {sb : b.State}
    (equiv : TraceEquivalent a b sa sb) (first : Input) :
    TraceEquivalent a b (a.step sa first) (b.step sb first) := by
  intro rest t
  simpa only [trace, stateAt_prepend] using equiv (prepend first rest) (t + 1)

theorem TraceEquivalent.output {a b : Module Input Output} {sa : a.State} {sb : b.State}
    (equiv : TraceEquivalent a b sa sb) (input : Input) : a.output sa = b.output sb :=
  equiv (fun _ => input) 0

/-- Each side samples the other side's current output before either state advances. -/
def connect {External OtherInput OtherOutput : Type}
    (a : Module Input Output) (b : Module OtherInput OtherOutput)
    (inputA : External → OtherOutput → Input) (inputB : External → Output → OtherInput) :
    Module External (Output × OtherOutput) where
  State := a.State × b.State
  output s := (a.output s.1, b.output s.2)
  step s external :=
    (a.step s.1 (inputA external (b.output s.2)), b.step s.2 (inputB external (a.output s.1)))

theorem connect_equivalent_left {External OtherInput OtherOutput : Type}
    {a replacement : Module Input Output} (b : Module OtherInput OtherOutput)
    (inputA : External → OtherOutput → Input) (inputB : External → Output → OtherInput)
    (sa : a.State) (sr : replacement.State) (sb : b.State)
    (equiv : TraceEquivalent a replacement sa sr) :
    TraceEquivalent (connect a b inputA inputB) (connect replacement b inputA inputB)
      (sa, sb) (sr, sb) := by
  intro external t
  have states : ∀ n,
      let lhs := (connect a b inputA inputB).stateAt (sa, sb) external n
      let rhs := (connect replacement b inputA inputB).stateAt (sr, sb) external n
      TraceEquivalent a replacement lhs.1 rhs.1 ∧ lhs.2 = rhs.2 := by
    intro n
    induction n with
    | zero => exact ⟨equiv, rfl⟩
    | succ n ih =>
      let lhs := (connect a b inputA inputB).stateAt (sa, sb) external n
      let rhs := (connect replacement b inputA inputB).stateAt (sr, sb) external n
      obtain ⟨sameTrace, sameContext⟩ := ih
      change TraceEquivalent a replacement lhs.1 rhs.1 at sameTrace
      change lhs.2 = rhs.2 at sameContext
      have sameOutput := sameTrace.output (inputA (external n) (b.output lhs.2))
      constructor
      · change TraceEquivalent a replacement
          (a.step lhs.1 (inputA (external n) (b.output lhs.2)))
          (replacement.step rhs.1 (inputA (external n) (b.output rhs.2)))
        rw [← sameContext]
        exact sameTrace.step _
      · change b.step lhs.2 (inputB (external n) (a.output lhs.1)) =
          b.step rhs.2 (inputB (external n) (replacement.output rhs.1))
        rw [sameContext, sameOutput]
  obtain ⟨sameTrace, sameContext⟩ := states t
  have sameOutput := sameTrace.output (inputA (external t)
    (b.output ((connect a b inputA inputB).stateAt (sa, sb) external t).2))
  exact Prod.ext sameOutput (congrArg b.output sameContext)

end Module

structure Size where
  width : Nat
  height : Nat
  widthPositive : 0 < width
  heightPositive : 0 < height

/-- Zero-based indices internally. The documented coordinate is (x + 1, y + 1). -/
abbrev Cell (g : Size) := Fin g.width × Fin g.height

private def previous {n : Nat} (i : Fin n) : Option (Fin n) :=
  if i.val = 0 then none else some ⟨i.val - 1, by omega⟩

private def following {n : Nat} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

def neighbor (g : Size) (cell : Cell g) : Direction → Option (Cell g)
  | .up => (previous cell.2).map fun y => (cell.1, y)
  | .right => (following cell.1).map fun x => (x, cell.2)
  | .down => (following cell.2).map fun y => (cell.1, y)
  | .left => (previous cell.1).map fun x => (x, cell.2)

/-- An outward-facing side of an internal cell. Its paired external input enters on that side. -/
abbrev Port (g : Size) := { edge : Cell g × Direction // neighbor g edge.1 edge.2 = none }
abbrev Boundary (g : Size) := Port g → Bool
abbrev State (g : Size) := Cell g → Signals
abbrev Config (g : Size) := Cell g → LUT

def sample (g : Size) (current : State g) (external : Boundary g)
    (cell : Cell g) (dir : Direction) : Bool :=
  match h : neighbor g cell dir with
  | some adjacent => (current adjacent).getLsbD dir.opposite.bit
  | none => external ⟨(cell, dir), h⟩

def circuit (g : Size) (luts : Config g) : Module (Boundary g) (Boundary g) where
  State := State g
  output current port := (current port.val.1).getLsbD port.val.2.bit
  step current external cell := lookup (luts cell) (pack (sample g current external cell))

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

end NCG2DLUT
