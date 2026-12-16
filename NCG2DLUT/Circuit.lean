import NCG2DLUT.Cell
import NCG2DLUT.Module

namespace NCG2DLUT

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

end NCG2DLUT
