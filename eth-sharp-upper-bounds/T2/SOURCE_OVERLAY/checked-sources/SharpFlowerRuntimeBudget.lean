import SharpFlowerNativeTrace
import SharpFlowerLocalPolynomial

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.SparseDfs

private theorem pair_cost (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

/-- The event and both charged writer inputs are polynomial in the two
adjacent *physical* stack files. This is not a bound on ghost proof state. -/
theorem RuntimeNode.Linked.local_footprint {V : Type} {n k w : ℕ} {h : Word}
    {cost : MainSparse.Form V→ℕ} {s next : List (RuntimeNode V n k)×ℕ}
    {q : Event} (e : RuntimeNode.Linked h w cost s next q) :
    let B:=(RuntimeNode.file h w s).length+(RuntimeNode.file h w next).length+1
    q.payload.length+1≤4*B ∧ (match q with
      | .inl g=>g.input.length+1
      | .inr l=>l.input.length+(mask l.add.width l.add.leaf).length+1)≤4*B := by
  cases e with
  | fork a l r L R tail value left right =>
    simp only [Event.payload,Sum.elim_inl,RuntimeNode.branchWire,BranchEvent.input,
      RuntimeNode.file,stateFile,RuntimeFrame.stackWord,List.map_cons,pair_cost,size]
    omega
  | pop a F tail value =>
    have frame : a.bitmap.length≤a.word.length := by
      change a.bitmap.length≤(pair (tally a.fuel) a.bitmap).length
      rw [pair_cost]
      omega
    simp only [Event.payload,Sum.elim_inr,RuntimeNode.leafWire,LeafEvent.input,
      RuntimeNode.file,stateFile,RuntimeFrame.stackWord,List.map_cons,pair_cost,size]
    omega

private theorem max_fold_bounded (xs : List ℕ) (a B : ℕ)
    (bound : ∀ x∈xs,x≤B) (ab : a≤B) : xs.foldl max a≤B := by
  induction xs generalizing a with
  | nil=>exact ab
  | cons x xs ih =>
    exact ih (max a x) (fun y yh=>bound y (List.mem_cons_of_mem _ yh))
      (max_le ab (bound x (by simp)))

/-- Do not mix the exponential clock with the workspace bound when summing
physical controller overhead. Time is additive; work tape radius is a max. -/
theorem controller_tariff_separate (state : ℕ→Word) (T W : ℕ→ℕ) (n B U Q : ℕ)
    (len : ∀ j≤n, (state j).length≤B)
    (time : ∀ j<n, T j≤U) (space : ∀ j<n, W j≤Q) :
    spent state T n≤n*(72*(B+1)+28*U+64) ∧
      spaceAt state W n≤72*(B+1)+28*Q+64 := by
  let price:=72*(B+1)+28*U+64
  have each (j : ℕ) (hj:j<n) : fee (state j) (state (j+1)) (T j)≤price := by
    have a:=len j (by omega)
    have b:=len (j+1) (by omega)
    have t:=time j hj
    unfold fee callPrice sweepTime width price
    rw [source_length,source_length]
    simp only [List.length_cons]
    omega
  have all_ (m : ℕ) (hm:m≤n) : spent state T m≤m*price := by
    induction m with
    | zero=>simp [spent]
    | succ m ih =>
      simp only [spent,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      rw [Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (each m (by omega))
  refine ⟨all_ n le_rfl,?_⟩
  unfold spaceAt
  apply max_fold_bounded _ _ _ _ (Nat.zero_le _)
  intro x mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have bound:=List.mem_range.mp hj
  have a:=len j (by omega)
  have b:=len (j+1) (by omega)
  have s:=space j bound
  unfold room sweepTime width
  rw [source_length,source_length]
  simp only [List.length_cons,max_le_iff]
  omega

#print axioms RuntimeNode.Linked.local_footprint
#print axioms controller_tariff_separate
end ETHSharpOuter.SparseDfs.Flower

