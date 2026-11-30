import Paper7.EuclideanPublishedSpectra
import Paper7.EuclideanLabelReindex

/-! Reconstruct the intermediate labelled tensor calculus from the distinct
physical site set in the published theorem. This includes all ambient axes,
repeated spatial positions, outside singleton legs and the actual spectrum
of each nonempty sublist of coordinates. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice EuclideanCuts
open scoped BigOperators Classical

variable {I : Type} [Fintype I] {K H : Type*} [Field K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem value_reindexed (φ : Point K I) {A B : Format I}
    (e : ∀ i, (A i).ix ≃ (B i).ix) (T : Coeff K A) : φ.value B (reindex e T) = φ.value A T := by
  have forward := φ.restrict (fun i a b => if e i a = b then 1 else 0) T
  have back := φ.restrict (fun i (b : (B i).ix) (a : (A i).ix) => if (e i).symm b = a then 1 else 0) (reindex e T)
  rw [reindex_localImage] at forward
  rw [reindex_localImage (fun i => (e i).symm)] at back
  have cancel : reindex (fun i => (e i).symm) (reindex e T) = T := by funext z; simp [reindex]
  rw [cancel] at back
  exact le_antisymm forward back

private theorem published_image [Nonempty I] (Q : PublishedPlacement K H) (x : I → H) {A B : Format I}
    (f : ∀ i, (A i).ix → (B i).ix → K) (T : Coeff K A) :
    Q.price x B (localImage f T) ≤ Q.price x A T :=
  Q.monotone x _ _ (image_restricts f T)

private theorem source_restricts_refl {A : Format I} (T : Coeff K A) : sourceRestricts T T := by
  let e (i : I) := Equiv.refl (A i).ix
  have h := image_restricts (fun i a b => if e i a = b then 1 else 0) T
  rw [reindex_localImage] at h
  exact h

private theorem price_reindexed [Nonempty I] (Q : PublishedPlacement K H) (x : I → H) {A B : Format I}
    (e : ∀ i, (A i).ix ≃ (B i).ix) (T : Coeff K A) : Q.price x B (reindex e T) = Q.price x A T := by
  have forward := published_image Q x (fun i a b => if e i a = b then 1 else 0) T
  have back := published_image Q x (fun i (b : (B i).ix) (a : (A i).ix) => if (e i).symm b = a then 1 else 0) (reindex e T)
  rw [reindex_localImage] at forward
  rw [reindex_localImage (fun i => (e i).symm)] at back
  have cancel : reindex (fun i => (e i).symm) (reindex e T) = T := by funext z; simp [reindex]
  rw [cancel] at back
  exact le_antisymm forward back

theorem published_pair_wire (Q : PublishedPlacement K H) (x : Bool → H) (q : ℕ) :
    Q.price x _ (wire (K := K) q) = dist (x false) (x true) * logDim q := by
  have eq : (![false,true] : Fin 2 → Bool) = finTwoEquiv := by
    apply funext
    exact (Fin.forall_fin_two (p := fun j => (![false,true] : Fin 2 → Bool) j = finTwoEquiv j)).2 ⟨rfl,rfl⟩
  have reference := Q.placedWire x q false true
  rw [eq] at reference
  have coordinates : reindex (pairFiber (finAxis q))
      (group (fun _ : Fin 2 => finAxis q) finTwoEquiv (rawDiagonal (Fin 2) (finAxis q))) =
      rawDiagonal (K := K) Bool (finAxis q) := numbered_pair q
  rw [← rawDiagonal_wire, ← coordinates, price_reindexed]
  exact reference

theorem published_binary_width [Nonempty I] (Q : PublishedPlacement K H) (x : I → H) :
    Q.price x _ (rawDiagonal (K := K) I (finAxis 2)) = Q.width.value (Finset.univ.image x) := by
  have occupied := Finset.univ_nonempty.image x
  refine (Q.binaryDiagonal x).trans ?_
  rw [occupiedDiagonal,if_pos occupied]
  exact Q.distinctBinaryWidth _ occupied

/-- Group exactly the labels at the same physical point, evaluate that
finite set, and pull the one normalized point back along the surjection. -/
theorem published_normalized (Q : PublishedPlacement K H) (lemmas : SpectrumLemmas K)
    (x : I → H) (varies : ∃ i j, x i ≠ x j) :
    ∃ ψ : Point K I, ∀ (A : Format I) (T : Coeff K A), T ≠ 0 →
      Q.price x A T = Q.width.value (Finset.univ.image x) * Real.logb 2 (ψ.value A T) := by
  obtain ⟨i,j,ne⟩ := varies
  letI : Nonempty I := ⟨i⟩
  let S := Finset.univ.image x
  let p : Fin S.card ↪ H := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let σ (i : I) := S.equivFin ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have at_site (i : I) : p (σ i) = x i := congrArg Subtype.val (S.equivFin.symm_apply_apply _)
  have onto : Function.Surjective σ := by
    intro z
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (S.equivFin.symm z).property
    refine ⟨a,S.equivFin.symm.injective ?_⟩
    exact Subtype.ext ((at_site a).trans ha)
  letI : Nontrivial (Fin S.card) :=
    ⟨⟨σ i,σ j,fun equal => ne ((at_site i).symm.trans ((congrArg p equal).trans (at_site j)))⟩⟩
  have same : x = p ∘ σ := funext fun k => (at_site k).symm
  have sites : Finset.univ.image (p : Fin S.card → H) = Finset.univ.image x := by
    ext z
    constructor
    · rintro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact (S.equivFin.symm a).property
    · rintro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨σ a,Finset.mem_univ _,at_site a⟩
  obtain ⟨φ,evaluate⟩ := Q.pointOnSet p
  obtain ⟨ψ,pull⟩ := lemmas.grouping σ onto φ
  refine ⟨ψ,fun A T nz => ?_⟩
  calc
    Q.price x A T = Q.price (p ∘ σ) A T := congrArg (fun y => Q.price y A T) same
    _ = _ := (evaluate σ A T nz).trans (by rw [sites,pull])

/-- Charge a partial binary copy by first placing the literal full diagonal
on its producing and consuming sites. The empty fibers are one-dimensional. -/
theorem published_binary_mask [Nonempty I] [DecidableEq I] (Q : PublishedPlacement K H) (x : I → H)
    (U : Finset I) (occupied : U.Nonempty) :
    Q.price x _ (rawMask (finAxis 2) U) = Q.width.value (U.image x) := by
  letI : Nonempty U := occupied.to_subtype
  let A := finAxis 2
  have coordinate : reindex (maskFiber A U) (group (fun _ : U => A) Subtype.val (rawDiagonal U A)) =
      rawMask (K := K) A U := regroup_diagonal A U
  change Q.price x _ (rawMask A U) = _
  rw [← coordinate, price_reindexed, ← Q.regroup, published_binary_width]
  congr 1
  ext v
  simp [Function.comp_def]

omit [Fintype I] in
private theorem positive_copy [DecidableEq I] (A : Axis) (U : Finset I) (ha : 0 < Fintype.card A.ix) :
    shared (K := K) A U ≠ 0 := by
  let a := Classical.choice (Fintype.card_pos_iff.mp ha)
  have value : shared (K := K) A U (fun _ _ => a) = 1 := by
    unfold shared
    exact if_pos ⟨a,fun _ _ => rfl⟩
  exact fun zero => one_ne_zero (value.symm.trans (congrFun zero _))

theorem published_shared_price [Nonempty I] [DecidableEq I] (Q : PublishedPlacement K H)
    (lemmas : SpectrumLemmas K) (x : I → H) (A : Axis) (U : Finset I)
    (positive : 0 < Fintype.card A.ix) (occupied : U.Nonempty) :
    Q.price x _ (shared A U) = Q.width.value (U.image x) * logDim (Fintype.card A.ix) := by
  by_cases varies : ∃ i j, x i ≠ x j
  · obtain ⟨φ,eval⟩ := published_normalized Q lemmas x varies
    let q := Fintype.card A.ix
    let B := finAxis q
    let e : A.ix ≃ B.ix := Fintype.equivFin A.ix
    have numbered : reindex (maskEquiv A B e U) (shared (K := K) A U) = shared B U :=
      shared_renumber A B e U
    have value : φ.value _ (shared A U) = φ.value _ (rawMask B U) := by
      rw [rawMask_shared B U occupied, ← numbered, value_reindexed]
    have binary_nz : rawMask (K := K) (finAxis 2) U ≠ 0 := by
      rw [rawMask_shared _ U occupied]
      exact positive_copy _ U (by decide)
    rw [eval _ _ (positive_copy A U positive), value, lemmas.maskDimension φ U occupied q positive,
      ← mul_assoc, ← eval _ _ binary_nz, published_binary_mask Q x U occupied]
  · let a := x (Classical.arbitrary I)
    have constant : x = fun _ => a := funext fun i => Classical.not_not.mp (fun ne => varies ⟨i,_,ne⟩)
    have unit_width := published_binary_width Q (fun _ : Unit => a)
    rw [Q.collapsed,Finset.image_const Finset.univ_nonempty] at unit_width
    rw [constant, Q.collapsed, Finset.image_const occupied, ← unit_width, zero_mul]

/-- The intermediate calculus of labelled tensors now follows from the
distinct-site assignment and the two fixed general spectral facts. -/
def PublishedPlacement.toPlaced (Q : PublishedPlacement K H) (lemmas : SpectrumLemmas K) : Placed K H where
  width := Q.width
  price := Q.price
  zero x A := Q.zero x A 0 rfl
  collapsed := Q.collapsed
  regroup := Q.regroup
  pairWire := published_pair_wire Q
  sharedLabel := published_shared_price Q lemmas
  diam_le x i j := (Q.diam_le x i j).trans_eq (published_binary_width Q x)
  normalized := published_normalized Q lemmas
  transport := Q.transport
  monotone := published_image Q
  independent x A U nz := Q.independent x A U nz _ _ ⟨source_restricts_refl _,source_restricts_refl _⟩
  congruent := Q.congruent
  homogeneous := Q.homogeneous

#print axioms published_pair_wire
#print axioms published_binary_width
#print axioms published_normalized
#print axioms published_binary_mask
#print axioms published_shared_price
#print axioms PublishedPlacement.toPlaced

end Paper7.CitedEuclidean
