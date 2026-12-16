import NCG2DLUT.Cell

namespace NCG2DLUT

def Direction.rotateCW : Direction → Direction
  | .up => .right
  | .right => .down
  | .down => .left
  | .left => .up

theorem Direction.rotate_opposite (d : Direction) :
    d.opposite.rotateCW = d.rotateCW.opposite := by cases d <;> rfl

theorem Direction.rotate_four (d : Direction) :
    d.rotateCW.rotateCW.rotateCW.rotateCW = d := by cases d <;> rfl

def rotateSignals (x : Signals) := x.rotateLeft 1

theorem rotate_bit (x : Signals) (d : Direction) :
    (rotateSignals x).getLsbD d.rotateCW.bit = x.getLsbD d.bit := by
  cases d <;> simp [rotateSignals, Direction.rotateCW, Direction.bit]

theorem rotate_four (x : Signals) :
    rotateSignals (rotateSignals (rotateSignals (rotateSignals x))) = x := by
  revert x
  decide +kernel

/-- Encode the sixteen rows in increasing input order, low bit first. -/
def encode (f : Signals → Signals) : LUT :=
  BitVec.ofBoolListLE ((List.range 64).map fun i =>
    (f (BitVec.ofNat 4 (i / 4))).getLsbD (i % 4))

theorem lookup_encode (f : Signals → Signals) (x : Signals) : lookup (encode f) x = f x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hx : x.toNat < 16 := x.isLt
  have bound : 4 * x.toNat + i < 64 := by omega
  have div : (4 * x.toNat + i) / 4 = x.toNat := by omega
  have rem : (4 * x.toNat + i) % 4 = i := by omega
  simp only [lookup, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight]
  let bits := (List.range 64).map fun j =>
    (f (BitVec.ofNat 4 (j / 4))).getLsbD (j % 4)
  exact (BitVec.getLsbD_ofBoolListLE (bs := bits) (i := 4 * x.toNat + i)).trans (by
    unfold bits
    simp [List.getD, bound, div, rem])

def rotateLUT (lut : LUT) : LUT :=
  encode fun x => rotateSignals (lookup lut (x.rotateRight 1))

theorem lookup_rotate (lut : LUT) (x : Signals) :
    lookup (rotateLUT lut) (rotateSignals x) = rotateSignals (lookup lut x) := by
  have inv : (rotateSignals x).rotateRight 1 = x := by
    exact (show ∀ y : Signals, (rotateSignals y).rotateRight 1 = y by decide +kernel) x
  simp only [rotateLUT, lookup_encode, inv]

theorem lookup_ext {a b : LUT} (h : ∀ x, lookup a x = lookup b x) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let x := BitVec.ofNat 4 (i / 4)
  have hx : x.toNat = i / 4 := by
    change i / 4 % 16 = i / 4
    omega
  have index : 4 * x.toNat + i % 4 = i := by omega
  have bit := congrArg (fun y : Signals => y.getLsbD (i % 4)) (h x)
  simpa [lookup, BitVec.getLsbD_setWidth, Nat.mod_lt i (by decide : 0 < 4), index] using bit

theorem rotateLUT_four (lut : LUT) :
    rotateLUT (rotateLUT (rotateLUT (rotateLUT lut))) = lut := by
  apply lookup_ext
  intro x
  conv => lhs; arg 2; rw [← rotate_four x]
  simp only [lookup_rotate]
  exact rotate_four _

end NCG2DLUT
