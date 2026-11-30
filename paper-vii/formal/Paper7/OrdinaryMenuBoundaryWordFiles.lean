import Paper7.OrdinaryMenuBoundarySpinFiles
import Paper7.OrdinaryMenuTruthWords

/-! The actual quotient-ring coefficient bytes of every positive-only
vertex table, with public source precision and the original signs. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive NativeDfsLeaf OrdinaryMenuProbe
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
abbrev probe {b : Bool} (x : Seen b) := x.1.1.d
abbrev word {b : Bool} (x : Seen b) := TruthWords.encode (probe (b:=b)) x
theorem field_file (b : Bool) : Prints (spinSrc b) (Probe.Data.source∘probe) :=
  (copy (spinSrc b)).first.first.second.first
theorem sum_file (b : Bool) : Prints (spinSrc b) (fun v=>word v
    (eqval (every v.1 v.2 false) (every v.1 v.2 true):TruthWords.Ring probe v)) := by
  have law:=TruthWords.sum_ probe (field_file b) (fun c v=>every v.1 v.2 c) (every_file b)
  apply law.congr
  intro v
  apply congrArg (word v)
  simp only [eqval,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
theorem right_word : Prints (spinSrc false) (fun v=>(Target.site obj false v.1).value v.2) := by
  apply (sum_file false).congr
  intro v
  exact congrArg (word v) (right_table v.1 v.2).symm
theorem left_word : Prints (spinSrc true) (fun v=>(Target.site obj true v.1).value v.2) := by
  let data:=copy (spinSrc true)
  let clause:=TruthWords.indicator probe (field_file true) (fun v=>some_ v.1 v.2) some_file
  let after_:=MaskFile.choose (data.first.then_ (clause_flag.reindex Prod.fst)) clause
    (TruthWords.literal probe (field_file true) true)
  apply (MaskFile.choose (data.first.then_ (copy_flag.reindex Prod.fst)) (sum_file true) after_).congr
  intro v
  change _=word v ((v.1.1.obj.left v.1.2).table (fun j=>SlotSpins.spin v.2 j.val))
  rw [left_table]
  cases kind_:tag v.1 <;>simp [row,←show tag v.1=v.1.1.kind (v.1.1.obj.lefts v.1.2) from rfl,kind_,word]
theorem output (b : Bool) : Prints (Vertex.spinSrc (src b)) (fun v=>(Target.site obj b v.1).value v.2) := by
  cases b
  · exact right_word
  · exact left_word

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables.output
