import Std

namespace NCG2DLUT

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

def run (m : Module Input Output) (s : m.State) (xs : List Input) : m.State :=
  xs.foldl m.step s

def TraceEquivalent (a b : Module Input Output) (sa : a.State) (sb : b.State) : Prop :=
  ∀ xs : List Input, a.output (a.run sa xs) = b.output (b.run sb xs)

variable {a b c : Module Input Output} {sa : a.State} {sb : b.State} {sc : c.State}

theorem TraceEquivalent.refl (a : Module Input Output) (s : a.State) :
    TraceEquivalent a a s s := fun _ => rfl

theorem TraceEquivalent.symm (h : TraceEquivalent a b sa sb) :
    TraceEquivalent b a sb sa := fun xs => (h xs).symm

theorem TraceEquivalent.trans (h : TraceEquivalent a b sa sb) (k : TraceEquivalent b c sb sc) :
    TraceEquivalent a c sa sc := fun xs => (h xs).trans (k xs)

theorem TraceEquivalent.output (h : TraceEquivalent a b sa sb) : a.output sa = b.output sb :=
  h []

theorem TraceEquivalent.step (h : TraceEquivalent a b sa sb) (i : Input) :
    TraceEquivalent a b (a.step sa i) (b.step sb i) := fun xs => h (i :: xs)

theorem stateAt_run (m : Module Input Output) (s : m.State) (u : Nat → Input) (t : Nat) :
    m.stateAt s u t = m.run s ((List.range t).map u) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stateAt, ih, run, List.range_succ]

theorem trace_iff [Nonempty Input] :
    TraceEquivalent a b sa sb ↔ ∀ u t, a.trace sa u t = b.trace sb u t := by
  constructor
  · intro h u t
    simp only [trace, stateAt_run]
    exact h _
  · intro h xs
    obtain ⟨fallback⟩ := ‹Nonempty Input›
    let u := fun (n : Nat) => xs[n]?.getD fallback
    have prefixEq : (List.range xs.length).map u = xs := by
      apply List.ext_getElem
      · simp
      · intro i _ hi
        simp [u, List.getElem?_eq_getElem hi]
    simpa only [trace, stateAt_run, prefixEq] using h u xs.length

/-- Each side samples the other side's current output before either state advances. -/
def connect {External OtherInput OtherOutput : Type}
    (a : Module Input Output) (b : Module OtherInput OtherOutput)
    (inputA : External → OtherOutput → Input) (inputB : External → Output → OtherInput) :
    Module External (Output × OtherOutput) where
  State := a.State × b.State
  output s := (a.output s.1, b.output s.2)
  step s external :=
    (a.step s.1 (inputA external (b.output s.2)), b.step s.2 (inputB external (a.output s.1)))

variable {External I O : Type} {l l' : Module Input Output} {r r' : Module I O}
    {sl : l.State} {sl' : l'.State} {sr : r.State} {sr' : r'.State}

theorem connect_congr (f : External → O → Input) (g : External → Output → I)
    (hl : TraceEquivalent l l' sl sl') (hr : TraceEquivalent r r' sr sr') :
    TraceEquivalent (connect l r f g) (connect l' r' f g) (sl, sr) (sl', sr') := by
  intro xs
  induction xs generalizing sl sl' sr sr' with
  | nil => exact Prod.ext hl.output hr.output
  | cons x xs ih =>
    have left := hl.step (f x (r.output sr))
    have right := hr.step (g x (l.output sl))
    change (connect l r f g).output ((connect l r f g).run
      (l.step sl (f x (r.output sr)), r.step sr (g x (l.output sl))) xs) =
      (connect l' r' f g).output ((connect l' r' f g).run
      (l'.step sl' (f x (r'.output sr')), r'.step sr' (g x (l'.output sl'))) xs)
    rw [← hr.output, ← hl.output]
    exact ih left right

theorem connect_equivalent_left (r : Module I O) (f : External → O → Input)
    (g : External → Output → I) (sl : l.State) (sl' : l'.State) (sr : r.State)
    (h : TraceEquivalent l l' sl sl') :
    TraceEquivalent (connect l r f g) (connect l' r f g) (sl, sr) (sl', sr) :=
  connect_congr f g h (.refl r sr)

theorem connect_equivalent_right (l : Module Input Output) (f : External → O → Input)
    (g : External → Output → I) (sl : l.State) (sr : r.State) (sr' : r'.State)
    (h : TraceEquivalent r r' sr sr') :
    TraceEquivalent (connect l r f g) (connect l r' f g) (sl, sr) (sl, sr') :=
  connect_congr f g (.refl l sl) h

end Module
end NCG2DLUT
