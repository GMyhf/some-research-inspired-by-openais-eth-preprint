import Paper7.NormalBarrierBalancedWitnessThickness

/-! A genuinely quadratic background on the w retained inputs. Its
restricted polynomial is extended by zero coefficients on all auxiliary
monomials. No restriction on extension multiplicities is required. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessThickness
open QuadraticVerifier WitnessSampling
open scoped BigOperators Classical
variable {I Y : Type*} [DecidableEq I] [Fintype I] [DecidableEq Y] [Fintype Y]

def leftMask (q : WitnessPins.Coeff I) (A j : Finset I) (s : Finset (I ⊕ Y)) : F :=
  if s.toRight=∅ then restrictCoeff q A j s.toLeft else 0

omit [Fintype Y] in
theorem leftMask_eval (q : WitnessPins.Coeff I) (A j k : Finset I) (hk : k ⊆ A) (hj : j ⊆ Aᶜ) :
    anf (leftMask (Y:=Y) q A j) (k.map .inl) = anf q (j∪k) := by
  have dis : Disjoint j A := Finset.disjoint_left.mpr (fun _ h => Finset.mem_compl.mp (hj h))
  calc
    _ = anf (restrictCoeff q A j) k := by
      let embed := (Finset.mapEmbedding (Function.Embedding.inl : I ↪ I ⊕ Y)).toEmbedding
      have sets : (k.map (Function.Embedding.inl : I ↪ I⊕Y)).powerset = k.powerset.map embed := by
        ext C
        rw [Finset.mem_powerset,Finset.subset_map_iff,Finset.mem_map]
        constructor
        · rintro ⟨u,hu,rfl⟩; exact ⟨u,Finset.mem_powerset.mpr hu,rfl⟩
        · rintro ⟨u,hu,rfl⟩; exact ⟨u,Finset.mem_powerset.mp hu,rfl⟩
      unfold anf
      rw [sets,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro t _
      change leftMask q A j (t.map (Function.Embedding.inl : I ↪ I⊕Y)) = _
      rw [←Finset.disjSum_empty,leftMask,Finset.toRight_disjSum,if_pos rfl,Finset.toLeft_disjSum]
    _ = _ := by rw [restricted_anf q A j k hk,Finset.sdiff_eq_self_of_disjoint dis,Finset.union_comm]

theorem leftMask_support (q : WitnessPins.Coeff I) (A j : Finset I)
    (degree : degreeAtMost 2 q) (s : Finset (I ⊕ Y)) (mem : s ∈ supportOf (leftMask q A j)) :
    s ⊆ A.map .inl ∧ s.card≤2 := by
  have alive := (Finset.mem_filter.mp mem).2
  change leftMask q A j s≠0 at alive
  by_cases aux : s.toRight=∅
  · rw [leftMask,if_pos aux] at alive
    obtain ⟨T,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero alive
    by_cases inter : T∩A=s.toLeft
    · have qt : q T≠0 := by simpa only [if_pos inter] using nz
      have small : T.card≤2 := by by_contra! big; exact qt (degree T big)
      have zero := s.card_toLeft_add_card_toRight
      rw [aux,Finset.card_empty,Nat.add_zero] at zero
      refine ⟨Finset.subset_map_inl.mpr ⟨inter ▸ Finset.inter_subset_right,aux⟩,?_⟩
      rw [←zero,←inter]
      exact (Finset.card_le_card Finset.inter_subset_left).trans small
    · simp only [if_neg inter,ne_eq,not_true_eq_false] at nz
  · simp [leftMask,aux] at alive

theorem nonzero_is_one {a : F} (ha : a≠0) : a=1 := by fin_cases a <;> simp_all

theorem quadratic_chart (A j s : Finset I) (hj : j⊆Aᶜ) (hs : s⊆A)
    (zeros : A.card-2≤2*(A.card-s.card))
    (q : WitnessPins.Coeff I) (degree : degreeAtMost 2 q) (alive : anf q (j∪s)≠0)
    (c : WitnessPins.Coeff (I ⊕ Y))
    (pr : ∀ k ⊆ A, anf q (j∪k)≠0 →
      ((∃ y : Finset Y, anf c ((j∪k).disjSum y) ≠ 0) ↔ k=s)) :
    2^((A.card-2+1)/2) ≤ (supportOf c).card*(1+A.card+A.card.choose 2) ∧
      ∃ M ∈ supportOf c, A.card≤M.toLeft.card+2 := by
  let Q : WitnessPins.Coeff (I ⊕ Y) := leftMask q A j
  have point : anf Q (s.map .inl)=1 := (leftMask_eval q A j s hs hj).trans (nonzero_is_one alive)
  have rel : ∀ B ⊆ A.map .inl, anf Q B≠0 →
      ((∃ Z ⊆ (Finset.univ : Finset Y).map .inr,
        anf c ((B ∪ (j.map .inl \ A.map .inl)) ∪ Z) ≠ 0) ↔ B=s.map .inl) := by
    intro B hB atB
    obtain ⟨k,hk,rfl⟩ := Finset.subset_map_iff.mp hB
    rw [projection c A j k hj]
    rw [show anf Q (k.map .inl) = anf q (j∪k) from leftMask_eval q A j k hk hj] at atB
    simpa only [Finset.map_inj] using pr k hk atB
  obtain ⟨len,M,hm,full⟩ := WitnessPins.quadratic_extension_lower c Q
    (A.map .inl) (j.map .inl) ((Finset.univ : Finset Y).map .inr) (s.map .inl)
    (Finset.map_subset_map.mpr hs) (Finset.disjoint_map_inl_map_inr _ _)
    (leftMask_support q A j degree) point rel
  simp only [Finset.card_map] at len full
  have lower : (M∩A.map (Function.Embedding.inl : I ↪ I⊕Y)).card ≤ M.toLeft.card := by
    obtain ⟨t,_,eq⟩ := Finset.subset_map_iff.mp (Finset.inter_subset_right (s₁:=M) (s₂:=A.map .inl))
    rw [eq,Finset.card_map]
    exact Finset.card_le_card (Finset.map_inl_subset_iff_subset_toLeft.mp (eq ▸ Finset.inter_subset_left))
  exact ⟨(Nat.pow_le_pow_right (by decide : 0<2) (show (A.card-2+1)/2≤A.card-s.card by omega)).trans len,
    M,hm,full.trans (Nat.add_le_add_right lower _)⟩

/-- The same small list resists every affine image with every qualifying
quadratic background and every original-coordinate-preserving extension. -/
theorem masked_affine (w : ℕ) (hw : 256≤w) :
    let n := w-prefixLength w
    ∃ W : Finset (Finset (Fin w)), W.Nonempty ∧ W.card≤2*w^3 ∧
      ∀ (e : WitnessSampling.Affine w) (q : Mask w) (a : ℕ)
        (c : WitnessPins.Coeff (Fin w ⊕ Fin a)),
        (∀ z, anf q.val z≠0 →
          ((∃ y : Finset (Fin a), anf c (z.disjSum y)≠0) ↔ (relabel e).symm z∈W)) →
        2^((n-2+1)/2) ≤ (supportOf c).card*(1+n+n.choose 2) ∧
          ∃ M ∈ supportOf c, n≤M.toLeft.card+2 := by
  let A := suffix w (schedule w hw).1
  obtain ⟨W,ne,size,_,all⟩ := affine_joint_buckets w hw
  refine ⟨W,ne,size,?_⟩
  intro e q a c cp
  obtain ⟨j,hj,s,hs,hit,zeros,one⟩ := all e q
  obtain ⟨bound,M,hm,inc⟩ := quadratic_chart A j s hj hs zeros q.val q.property.1 hit c
    (fun k hk nz => (cp (j∪k) nz).trans (one k hk))
  have cards : A.card = w-prefixLength w := (suffix_counts w (schedule w hw).1).2
  exact ⟨cards ▸ bound,M,hm,cards ▸ inc⟩

end Paper7.NormalBarrier.WitnessThickness

#print axioms Paper7.NormalBarrier.WitnessThickness.quadratic_chart
#print axioms Paper7.NormalBarrier.WitnessThickness.masked_affine
