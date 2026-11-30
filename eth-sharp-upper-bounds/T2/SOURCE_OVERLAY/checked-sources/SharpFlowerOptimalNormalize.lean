import SharpFlowerOptimalSlots

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7.MainSparse

variable {n : ℕ}

def relabelRows (R : List (Finset (Fin (2*n)))) : Form (Fin n) :=
  R.toFinset.image (transportClause (actualLitEquiv n))

theorem relabel_mem (R : List (Finset (Fin (2*n)))) (C : Finset (Fin (2*n))) :
    transportClause (actualLitEquiv n) C∈relabelRows R ↔ C∈R := by
  simp [relabelRows,Finset.mem_image,(transport_inj (actualLitEquiv n)).eq_iff]

theorem clause_roundtrip (C : Cl (Fin n)) :
    transportClause (actualLitEquiv n) (C.map (actualLitEquiv n).symm.toEmbedding)=C := by
  ext z
  simp [transportClause]

private theorem minimal_mem_source {U : Type} [DecidableEq U] (F : Form U) (D : Cl U) :
    D∈minimal F ↔ D∈F ∧ ∀ E∈F, ¬ E ⊂ D := by
  constructor
  · intro h
    have hd : D∈F ∧ ∀ E∈F, E⊆D → D⊆E := Finset.mem_filter.mp h
    refine ⟨hd.1,?_⟩
    intro E e below
    obtain ⟨sub,neq⟩ := Finset.ssubset_iff_subset_ne.mp below
    exact neq (Finset.Subset.antisymm sub (hd.2 E e sub))
  · rintro ⟨from_,small⟩
    apply Finset.mem_filter.mpr
    refine ⟨from_,?_⟩
    intro E e below
    by_cases eq : E=D
    · subst E
      exact Finset.Subset.rfl
    · exact False.elim (small E e (Finset.ssubset_iff_subset_ne.mpr ⟨below,eq⟩))

private theorem transport_strict (A B : Finset (Fin (2*n))) :
    transportClause (actualLitEquiv n) A ⊂ transportClause (actualLitEquiv n) B ↔ A⊂B := by
  simp only [Finset.ssubset_iff_subset_ne,transport_subset,ne_eq,
    (transport_inj (actualLitEquiv n)).eq_iff]

theorem relabel_minimal (rows : List (Finset (Fin (2*n)))) (positive : 0<rows.length) :
    let q : NormInput := ⟨2*n,rows,positive⟩
    relabelRows (q.acc q.rows.length) = minimal (relabelRows q.rows) := by
  intro q
  ext D
  obtain ⟨C,rfl⟩ : ∃ C, transportClause (actualLitEquiv n) C=D :=
    ⟨_,clause_roundtrip D⟩
  rw [relabel_mem,q.exact_minimal,minimal_mem_source,relabel_mem]
  refine and_congr_right (fun _=>⟨?_,?_⟩)
  · intro min E e sub
    obtain ⟨A,rfl⟩ : ∃ A, transportClause (actualLitEquiv n) A=E := ⟨_,clause_roundtrip E⟩
    exact min A ((relabel_mem _ _).mp e) ((transport_strict _ _).mp sub)
  · intro min A e sub
    exact min _ ((relabel_mem _ _).mpr e) ((transport_strict _ _).mpr sub)
theorem actual_units (q : UnitsRequest) :
    relabelRows q.units = units (transportClause (actualLitEquiv q.vars) q.H) := by
  ext C
  simp only [relabelRows,Finset.mem_image,List.mem_toFinset,units]
  constructor
  · rintro ⟨U,h,rfl⟩
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp mem with a|b
    · by_cases yes : evenLit i∈q.H
      · have eq : U={oddLit i} := by simpa [yes] using a
        subst U
        refine ⟨(i,true),?_,?_⟩
        · exact Finset.mem_map.mpr ⟨evenLit i,yes,actualLit_even i⟩
        · simp [transportClause,Paper7.MainSparse.flip,actualLitEquiv]
      · simp [yes] at a
    · by_cases yes : oddLit i∈q.H
      · have eq : U={evenLit i} := by simpa [yes] using b
        subst U
        refine ⟨(i,false),?_,?_⟩
        · exact Finset.mem_map.mpr ⟨oddLit i,yes,actualLit_odd i⟩
        · simp [transportClause,Paper7.MainSparse.flip,actualLitEquiv]
      · simp [yes] at b
  · rintro ⟨⟨i,b⟩,present,rfl⟩
    have slot : actualSlot (i,b)∈q.H := by
      have m : actualLitEquiv q.vars (actualSlot (i,b))∈transportClause (actualLitEquiv q.vars) q.H := by
        have e : actualLitEquiv q.vars (actualSlot (i,b)) = (i,b) := (actualLitEquiv q.vars).apply_symm_apply _
        simpa only [e] using present
      simpa [transportClause] using m
    cases b
    · refine ⟨{evenLit i}, List.mem_flatMap.mpr ⟨i,by simp,?_⟩,?_⟩
      · exact List.mem_append.mpr (Or.inr (by simp [show oddLit i∈q.H from slot]))
      · simp [transportClause,Paper7.MainSparse.flip,actualLitEquiv]
    · refine ⟨{oddLit i}, List.mem_flatMap.mpr ⟨i,by simp,?_⟩,?_⟩
      · exact List.mem_append.mpr (Or.inl (by simp [show evenLit i∈q.H from slot]))
      · simp [transportClause,Paper7.MainSparse.flip,actualLitEquiv]

#print axioms relabel_minimal
#print axioms actual_units
end ETHSharpOuter.SparseDfs.Flower





