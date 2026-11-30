import Paper7.AlgebraPermissionDiracClosure
import Paper7.AlgebraPermissionDiracLongest

/-! The degree-sum adjacent-position argument on the original path;
no Hamiltonian or connectivity conclusion is an input premise. -/
namespace Paper7.PermissionDirac
open Function Finset Equiv
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop} {m : ℕ}

theorem adjacent_position (loop : Irreflexive R) (f : Fin (m+1) ↪ V)
    (first : ∀ v, R (f 0) v → ∃ i, f i=v)
    (last : ∀ v, R (f (Fin.last m)) v → ∃ i, f i=v)
    (budget : Fintype.card V ≤ (neighbors (R:=R) (f 0)).card +
      (neighbors (R:=R) (f (Fin.last m))).card) :
    ∃ k : ℕ, ∃ hk : k+1<m+1,
      R (f 0) (f ⟨k+1,hk⟩) ∧ R (f (Fin.last m)) (f ⟨k,by omega⟩) := by
  let A : Finset (Fin (m+1)) := univ.filter (fun i=>R (f 0) (f i))
  let B : Finset (Fin (m+1)) := univ.filter (fun i=>R (f (Fin.last m)) (f (i-1)))
  have a0 : (0:Fin (m+1))∉A := by simpa only [A,mem_filter,mem_univ,true_and] using loop (f 0)
  have neg : (-1:Fin (m+1))=Fin.last m := Fin.ext (by simp [Fin.coe_neg_one])
  have b0 : (0:Fin (m+1))∉B := by
    simpa only [B,mem_filter,mem_univ,true_and,zero_sub,neg] using loop (f (Fin.last m))
  have ac : A.card=(neighbors (R:=R) (f 0)).card := by
    rw [count_indices f (f 0) first,Fintype.card_subtype]
  have bc : B.card=(neighbors (R:=R) (f (Fin.last m))).card := by
    rw [count_indices f (f (Fin.last m)) last]
    let e : {i : Fin (m+1) // R (f (Fin.last m)) (f (i-1))} ≃
        {i : Fin (m+1) // R (f (Fin.last m)) (f i)} :=
      (Equiv.subRight (1:Fin (m+1))).subtypeEquiv (fun _=>Iff.rfl)
    exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e)
  have bound : m+1≤Fintype.card V := by simpa using Fintype.card_le_of_embedding f
  have common : ∃ i, i∈A ∧ i∈B := by
    by_contra! no
    have dis : Disjoint A B := disjoint_left.mpr (fun i ha hb=>no i ha hb)
    have missing : (0:Fin (m+1))∉A∪B := by simp only [mem_union,not_or];exact ⟨a0,b0⟩
    have proper : A∪B ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _,fun eq=>missing (eq.symm ▸ mem_univ _)⟩
    have fewer := card_lt_card proper
    rw [card_union_of_disjoint dis,card_univ,Fintype.card_fin,ac,bc] at fewer
    omega
  obtain ⟨i,ia,ib⟩ := common
  have nz : i≠0 := fun h=>a0 (h ▸ ia)
  have positive : 0 < i.val := by
    by_contra! no
    exact nz (Fin.ext (by simp only [Fin.val_zero];omega))
  have hi := i.isLt
  refine ⟨i.val-1,by omega,?_,?_⟩
  · have h := (mem_filter.mp ia).2
    convert h using 1
    exact congrArg f (Fin.ext (by simp;omega))
  · have h := (mem_filter.mp ib).2
    convert h using 1
    exact congrArg f (Fin.ext (Fin.val_sub_one_of_ne_zero nz).symm)

#print axioms adjacent_position
end Paper7.PermissionDirac
