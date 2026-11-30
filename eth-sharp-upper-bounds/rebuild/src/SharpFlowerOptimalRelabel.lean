import SharpFlowerOptimalRefine
import Paper7.MainSparseChoice

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7.MainSparse

variable {V : Type} [DecidableEq V] {k : ℕ}

def transportClause {n : ℕ} (e : Fin n ≃ Lit V) (C : Finset (Fin n)) : Cl V :=
  C.map e.toEmbedding

omit [DecidableEq V] in
theorem transport_inj {n : ℕ} (e : Fin n ≃ Lit V) : Function.Injective (transportClause e) := by
  intro A B h
  ext z
  have zg : e z∈transportClause e A ↔ e z∈transportClause e B := h ▸ Iff.rfl
  simpa [transportClause] using zg

omit [DecidableEq V] in
theorem transport_subset {n : ℕ} (e : Fin n ≃ Lit V) (A B : Finset (Fin n)) :
    transportClause e A ⊆ transportClause e B ↔ A⊆B := by
  constructor
  · intro sub z hz
    have eq : e z ∈ transportClause e A := by simpa [transportClause] using hz
    simpa [transportClause] using sub eq
  · intro sub
    exact Finset.map_subset_map.mpr sub

def transportForm (x : ScanInput k) (e : Fin x.n ≃ Lit V) : Form V :=
  x.rows.toFinset.image (transportClause e)

theorem violation_transport (x : ScanInput k) (e : Fin x.n ≃ Lit V)
    (uniq : x.rows.Nodup) (c : ℕ) (H : Finset (Fin x.n)) :
    violation (transportForm x e) x.M c (transportClause e H) ↔ x.bad c H := by
  have card : ((transportForm x e).filter (fun C:Cl V=>C.card=c ∧ transportClause e H⊆C)).card
      =(x.rows.filter (fun C=> H⊆C ∧ C.card=c)).length := by
    rw [←List.toFinset_card_of_nodup (uniq.filter (fun C=> H⊆C ∧ C.card=c))]
    have maps : (transportForm x e).filter (fun C:Cl V=>C.card=c ∧ transportClause e H⊆C)
      = ((x.rows.filter (fun C=>H⊆C ∧ C.card=c)).toFinset).image (transportClause e) := by
      ext C
      simp only [transportForm,Finset.mem_filter,Finset.mem_image,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨D,h,rfl⟩,sz,inc⟩
        exact ⟨D,⟨h,(transport_subset e _ _).mp inc,by simpa [transportClause] using sz⟩,rfl⟩
      · rintro ⟨D,⟨h,inc,sz⟩,rfl⟩
        exact ⟨⟨D,h,rfl⟩,by simpa [transportClause] using sz,(transport_subset e _ _).mpr inc⟩
    rw [maps,Finset.card_image_of_injective _ (transport_inj e)]
  unfold violation ScanInput.bad degree selected
  rw [card]
  simp [transportClause]

/-- Source exact numeric selector refines arbitrary-optimal MainSparse
choice. The proof uses min width/max heart only and never equates trees. -/
theorem optimum_of_numeric (x : ScanInput k) (e : Fin x.n ≃ Lit V)
    (uniq : x.rows.Nodup) (wide : ∀ C∈x.rows, (C : Finset (Fin x.n)).card≤k)
    (h : (x.incumbent x.limit).2<(k+1)*(k+1)) :
    let q:=x.query (x.incumbent x.limit).1
    Optimal (transportForm x e) x.M (q.target,transportClause e q.H) := by
  have o := x.optimal_numeric wide h
  refine ⟨(violation_transport x e uniq _ _).mpr o.1,?_⟩
  intro p hp
  let H := p.2.map e.symm.toEmbedding
  have same : transportClause e H=p.2 := by
    ext z
    simp [transportClause,H]
  have b : x.bad p.1 H := (violation_transport x e uniq _ _).mp (by simpa only [same] using hp)
  have ord := o.2 p.1 H b
  simpa [before,transportClause,H] using ord

theorem no_violation_of_sentinel (x : ScanInput k) (e : Fin x.n ≃ Lit V)
    (uniq : x.rows.Nodup) (wide : ∀ C∈x.rows, (C : Finset (Fin x.n)).card≤k)
    (stop : (x.incumbent x.limit).2=(k+1)*(k+1)) :
    ∀ c C, ¬violation (transportForm x e) x.M c C := by
  intro c C bad
  let H := C.map e.symm.toEmbedding
  have same : transportClause e H=C := by
    ext z
    simp [transportClause,H]
  exact (x.sentinel_no_bad wide).mp stop c H
    ((violation_transport x e uniq c H).mp (by simpa only [same] using bad))

#print axioms no_violation_of_sentinel
#print axioms optimum_of_numeric
end ETHSharpOuter.SparseDfs.Flower

