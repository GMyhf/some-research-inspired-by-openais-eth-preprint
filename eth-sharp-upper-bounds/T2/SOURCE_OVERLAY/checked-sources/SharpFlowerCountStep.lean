import SharpFlowerMaskTest
import Paper7.NativeDfsComparedFields
import SharpSparseAccumulator

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 ETHSharpOuter.SparseDfs
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask)

private def token (b : Bool) : List Bool := if b then [true] else []

theorem tokenize (xs : List Bool) : xs.flatMap token = tally (xs.countP id) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [token,tally,ih,List.replicate_succ]

theorem bits_weight {n : ℕ} (C : Finset (Fin n)) : (bits C).countP id=C.card := by
  let pred (i : Fin n) := decide (i∈C)
  let row := (List.finRange n).filter pred
  have h : row.toFinset=C := by
    change ((List.finRange n).filter pred).toFinset=C
    rw [List.toFinset_filter,List.toFinset_finRange]
    ext x
    simp [pred]
  have nd : row.Nodup := (List.nodup_finRange n).filter pred
  unfold bits
  rw [List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter]
  change row.length=C.card
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card h)

theorem actual_card {α : Type} {n : α→ℕ} (C : (a : α)→Finset (Fin (n a))) :
    Prints (fun a=>bits (C a)) (fun a=>tally (C a).card) := by
  apply (substitute (fun a=>bits (C a)) token).congr
  intro a
  rw [tokenize,bits_weight]

structure ScoredRow where
  row : Row
  target : ℕ
  width : ℕ
  prev : ℕ

def ScoredRow.input (a : ScoredRow) : Word :=
  pair a.row.input (pair (tally a.target) (mask a.width a.prev))

def ScoredRow.hit (a : ScoredRow) : Prop := a.row.H⊆a.row.C ∧ a.row.C.card=a.target

instance (a : ScoredRow) : Decidable a.hit := inferInstanceAs (Decidable (a.row.H⊆a.row.C ∧ a.row.C.card=a.target))

theorem actual_hit : Prints ScoredRow.input (fun a=>[decide a.hit]) := by
  classical
  let src := ScoredRow.input
  have row : Prints src (fun a : ScoredRow=>a.row.input) := fst_ _ _
  have tail_ : Prints src (fun a : ScoredRow=>pair (tally a.target) (mask a.width a.prev)) := snd_ _ _
  have r : Prints src (fun a : ScoredRow=>pair (bits a.row.H) (bits a.row.C)) := row
  have b : Prints src (fun a : ScoredRow=>[decide (a.row.H⊆a.row.C)]) :=
    row.then_ (actual_subset.reindex ScoredRow.row)
  have size_ := r.second.then_ (actual_card (fun a : ScoredRow=>a.row.C))
  let x := fun a : ScoredRow=>tally a.row.C.card
  let y := fun a : ScoredRow=>tally a.target
  have left : Prints src (fun a : ScoredRow=>[decide (a.row.C.card<a.target)]) :=
    ((size_.both tail_.first).then_ (lessThan x y)).congr (fun a=>by simp [x,y,tally])
  have right : Prints src (fun a : ScoredRow=>[decide (a.target<a.row.C.card)]) :=
    ((tail_.first.both size_).then_ (lessThan y x)).congr (fun a=>by simp [x,y,tally])
  have notRight := right.then_ (substitute _ (fun b=>[!b]))
  have eq_ := Paper7.NativeDfsLeaf.MaskFile.choose left (constant src [false]) notRight
  apply (Paper7.NativeDfsLeaf.MaskFile.choose b eq_ (constant src [false])).congr
  intro a
  by_cases h : a.row.H⊆a.row.C <;> by_cases q : a.row.C.card<a.target <;>
    by_cases p : a.target<a.row.C.card <;> simp [ScoredRow.hit,h,q,p] <;> omega

/-- In one genuine ordinary step, update the fixed-width count iff the
actual clause contains the candidate heart and has the prescribed width. -/
theorem actual_count_step :
    Prints ScoredRow.input (fun a =>
      mask a.width (if a.hit then (a.prev+1)%2^a.width else a.prev)) := by
  classical
  let src := ScoredRow.input
  have tail_ : Prints src (fun a : ScoredRow=>pair (tally a.target) (mask a.width a.prev)) := snd_ _ _
  let args (a : ScoredRow) : Addition := ⟨a.width,a.prev,1⟩
  have one_ : Prints src (fun a : ScoredRow=>mask a.width 1) := by
    let s : ScoredRow→Paper7.NativeDfsLeaf.MaskFile.Cursor := fun a => ⟨a.width,0,by positivity⟩
    let m := fun a : ScoredRow=>mask a.width a.prev
    have zeros : Prints src (fun a : ScoredRow=>mask a.width 0) := by
      apply (tail_.second.then_ (substitute m (fun _=>[false]))).congr
      intro a
      rw [←List.map_eq_flatMap,List.map_const',Paper7.NativeDfsLeaf.MaskFile.size]
      exact (Paper7.NativeBinary.low_zero _).symm
    exact (zeros.then_ (Paper7.NativeDfsLeaf.MaskFile.advanced.reindex s)).then_
      (dropOne (fun a : ScoredRow=>decide (0+1=2^a.width)) (fun a=>mask a.width 1))
  have plus_ := (tail_.second.both one_).then_ (modular_add.reindex args)
  apply (Paper7.NativeDfsLeaf.MaskFile.choose actual_hit plus_ tail_.second).congr
  intro a
  by_cases h:a.hit <;> simp [h,args]

#print axioms actual_hit
#print axioms actual_count_step
end ETHSharpOuter.SparseDfs.Flower


