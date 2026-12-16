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

end NCG2DLUT
