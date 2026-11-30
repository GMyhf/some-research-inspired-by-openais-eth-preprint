import SharpFlowerPetal

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (choose)

/-- Definitional selected-row contribution for the two raw children.
The heart and flipped units are separate insertions. -/
def RawChildRow (s : ScoredRow) (right : Bool) : List (Finset (Fin s.row.n)) :=
  if s.hit then if right then [s.row.C \ s.row.H] else [] else [s.row.C]

def rawPairInput (s : ScoredRow) : Word := s.input

theorem each_raw_child_row (right : Bool) :
    Prints rawPairInput (fun s=> records (RawChildRow s right)) := by
  let src := rawPairInput
  have frame_ : Prints src (fun s : ScoredRow=>pair s.row.input (pair (tally s.target)
      (Paper7.NativeDfsLeaf.MaskFile.mask s.width s.prev))) := copy _
  have C : Prints src (fun s=>bits s.row.C) := frame_.first.second
  have b : Prints src (fun s=>[decide s.hit]) := actual_hit
  have petal := frame_.first.then_ (actual_petal.reindex ScoredRow.row)
  have pol : Prints src (fun s=>records (if right then [s.row.C \ s.row.H] else [])) := by
    cases right
    · exact constant src []
    · exact petal.both (constant src [])
  have same : Prints src (fun s=>records [s.row.C]) := C.both (constant src [])
  apply (choose b pol same).congr
  intro s
  by_cases h : s.hit <;> simp [RawChildRow,h]

theorem paired_raw_child_row :
    Prints rawPairInput (fun s => pair (records (RawChildRow s false)) (records (RawChildRow s true))) :=
  (each_raw_child_row false).both (each_raw_child_row true)

/-- True count record for a child, paired with its retained (normalized)
row data. This is the private compact-row analogue of Frame.file. -/
def childFrame (fuel : ℕ) (rows : Word) : Word := pair (tally fuel) rows

structure ChildRows where
  d : ℕ
  left : Word
  right : Word

def ChildRows.input (a : ChildRows) : Word :=
  pair (tally (a.d+1)) (pair a.left a.right)

def ChildRows.packet (a : ChildRows) : Word :=
  pair (childFrame a.d a.left) (childFrame a.d a.right)

theorem packet_fuels (a : ChildRows) : a.d = a.d + 1 - 1 ∧ a.d < a.d+1 := by omega

/-- Real ordinary writer: physically remove one tick from the positive
parent fuel, then put the decremented fuel on each supplied child row
file. This function does not claim to normalize the two row files. -/
theorem actual_child_frames : Prints ChildRows.input ChildRows.packet := by
  let src := ChildRows.input
  have f : Prints src (fun a=>tally (a.d+1)) := fst_ _ _
  have p := f.then_ (predecessor (fun a : ChildRows=>a.d))
  have raw : Prints src (fun a=>pair a.left a.right) := snd_ _ _
  exact (p.both raw.first).both (p.both raw.second)

#print axioms each_raw_child_row
#print axioms actual_child_frames
end ETHSharpOuter.SparseDfs.Flower

