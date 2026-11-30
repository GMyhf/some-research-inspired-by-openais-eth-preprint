import SharpFlowerChildPacket
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)

theorem records_append {n : ℕ} (a b : List (Finset (Fin n))) :
    records (a++b) = records a ++ records b := by
  induction a with
  | nil=>rfl
  | cons x a ih =>
    change pair (bits x) (records (a++b)) = pair (bits x) (records a) ++ records b
    rw [ih]
    change Fields.unary (bits x).length ++ (bits x ++ (records a ++ records b)) =
      (Fields.unary (bits x).length ++ (bits x ++ records a)) ++ records b
    simp only [List.append_assoc]

structure CollectOne where
  row : ScoredRow
  left : List (Finset (Fin row.row.n))
  right : List (Finset (Fin row.row.n))

def CollectOne.input (a : CollectOne) : Word :=
  pair a.row.input (pair (records a.left) (records a.right))

def CollectOne.output (a : CollectOne) : Word :=
  pair (records (RawChildRow a.row false++a.left)) (records (RawChildRow a.row true++a.right))

/-- Physical append of the two emitted raw contributions. No emitted clause
record is supplied by the caller, and no previously accumulated raw row is
discarded. This is a single stage, not the full collector. -/
theorem actual_collect_one : Prints CollectOne.input CollectOne.output := by
  let s := CollectOne.input
  have f : Prints s (fun a=>a.row.input) := fst_ _ _
  have rest : Prints s (fun a=>pair (records a.left) (records a.right)) := snd_ _ _
  have contrib := f.then_ (paired_raw_child_row.reindex CollectOne.row)
  apply ((contrib.first.append rest.first).both (contrib.second.append rest.second)).congr
  intro a
  simp only [CollectOne.output,records_append]

#print axioms actual_collect_one
end ETHSharpOuter.SparseDfs.Flower
