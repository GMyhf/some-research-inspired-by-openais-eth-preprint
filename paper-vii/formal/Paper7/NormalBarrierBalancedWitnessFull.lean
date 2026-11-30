import Paper7.NormalBarrierBalancedWitnessLift
import Paper7.NormalBarrierBalancedWitnessAffinePhase

/-! Every affine reparameterization of all original bits of the balanced
counterexample, followed by an unrestricted existential extension that
retains those original bits. All claims concern one witness list. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessThickness
open QuadraticVerifier WitnessSampling WitnessAffinePhase WitnessPivots WitnessRestriction
open scoped BigOperators Classical

theorem listBit_one (W : Finset (Finset (Fin w))) (x : X w) :
    BalancedWitness.listBit (listWords W) x = 1 ↔ (WitnessSampling.coordinates w).symm x∈W := by
  unfold BalancedWitness.listBit listWords
  rw [ite_eq_left_iff]
  have comp : (WitnessSampling.coordinates w).symm x =
      (setWord w).symm ((BalancedWitness.wordField w).symm x) := rfl
  rw [comp]
  constructor
  · intro h
    by_contra no
    have miss : (BalancedWitness.wordField w).symm x∉W.toList.map (setWord w) := by
      rintro m
      obtain ⟨s,hs,eq⟩ := List.mem_map.mp m
      exact no (by rw [←eq,Equiv.symm_apply_apply]; simpa using hs)
    have : (0:F)=1 := h miss
    exact zero_ne_one this
  · intro h miss
    exact (miss (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr h,Equiv.apply_symm_apply _ _⟩)).elim

theorem zero_background {t : BalancedWitness.Domain w m} (nz : 1+phaseValue t≠0) :
    phaseValue t=0 := by
  generalize eq : phaseValue t=a at nz ⊢
  fin_cases a
  · rfl
  · exact (nz (by decide)).elim

abbrev Frame (N w m : ℕ) := X N ≃ᵃ[F] BalancedWitness.Domain w m

theorem frame_exists (w m : ℕ) : Nonempty (Frame (1+w+2*m) w m) := by
  have dims : Module.finrank F (X (1+w+2*m)) = Module.finrank F (BalancedWitness.Domain w m) := by
    simp only [BalancedWitness.Domain,BalancedWitness.PairSpace,X,Module.finrank_prod,
      Module.finrank_fin_fun,Module.finrank_self]
    omega
  exact ⟨(LinearEquiv.ofFinrankEq _ _ dims).toAffineEquiv⟩

theorem chart (E : Frame N w m) :
    ∃ (p : Fin w ↪ Fin N) (origin : Finset (Fin N)) (e : WitnessSampling.Affine w) (q : Mask w),
      ∀ z, (E (WitnessSampling.coordinates N (WitnessPivots.pinned p origin z))).1
        = e (WitnessSampling.coordinates w z) ∧
        anf q.val z = 1 + phaseValue (E (WitnessSampling.coordinates N (WitnessPivots.pinned p origin z))) := by
  let L := (LinearMap.fst F (X w) (BalancedWitness.PairSpace m × F)).comp E.linear.toLinearMap
  have onto : Function.Surjective L := by
    intro y
    obtain ⟨v,hv⟩ := E.linear.surjective (y,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  obtain ⟨p,U,he⟩ := full_minor L onto
  let origin := (WitnessSampling.coordinates N).symm (E.symm 0)
  let base := WitnessSampling.coordinates N (origin \ freeSet p)
  let D := E.linear.toLinearMap.comp (insertLinear p)
  let o := E base
  let e := U.toAffineEquiv.trans (AffineEquiv.vaddConst F o.1)
  have chosen (z : Finset (Fin w)) :
      E (WitnessSampling.coordinates N (WitnessPivots.pinned p origin z)) =
        D (WitnessSampling.coordinates w z)+o := by
    rw [pinned_coordinates]
    exact E.map_vadd base _
  have non : ∃ z, anf (mask D o) z≠0 := by
    obtain ⟨z,hz⟩ := origin_in_chart p origin
    refine ⟨z,?_⟩
    rw [mask_eval,←chosen,hz]
    simp [origin,phaseValue,dot]
  let q : Mask w := ⟨mask D o,mask_degree D o,non⟩
  refine ⟨p,origin,e,q,?_⟩
  intro z
  rw [chosen]
  refine ⟨?_,mask_eval D o z⟩
  change L (insertLinear p (WitnessSampling.coordinates w z))+o.1 = U (WitnessSampling.coordinates w z)+o.1
  rw [he]

/-- One full formal statement of the strengthening in the source. Every
binary affine choice of all N original coordinates can be the supplied
frame. Its codomain is exactly the original x, paired y, b input space. -/
theorem nb2c_half (w : ℕ) (hw : 256≤w) :
    let m := w/2
    let n := w-prefixLength w
    let N := 1+w+2*m
    ∃ W : Finset (Finset (Fin w)), W.Nonempty ∧ W.card≤2*w^3 ∧
      let rows := listWords W
      let C := BalancedWitness.listBit rows
      (BalancedWitness.program rows m).length ≤ 2*w^3*(4*w+4)+4*m+5 ∧
      (∀ x, BalancedWitness.bitEquiv ((BalancedWitness.program rows m).eval x)
        = BalancedWitness.value C (BalancedWitness.coordinates w m x)) ∧
      Fintype.card {z : BalancedWitness.Domain w m // BalancedWitness.value C z=1}=2^(w+2*m) ∧
      2^(2*m)≤(BalancedWitness.support C m).card ∧
      (∀ (A : AffineSubspace F (BalancedWitness.Domain w m)), (A : Set (BalancedWitness.Domain w m)).Nonempty →
        (∀ z∈A, BalancedWitness.value C z=1) → m≤Module.finrank F (BalancedWitness.Domain w m ⧸ A.direction)) ∧
      (∀ (r : ℕ) (L : BalancedWitness.Domain w m →ₗ[F] X r) (g : X r → F),
        (∀ z, BalancedWitness.value C z=g (L z)) → 2*m≤r) ∧
      ∀ (E : Frame N w m) (a : ℕ) (c : WitnessPins.Coeff (Fin N ⊕ Fin a)),
        (∀ z : Finset (Fin N), (∃ y : Finset (Fin a), anf c (z.disjSum y)≠0) ↔
          BalancedWitness.value C (E (WitnessSampling.coordinates N z))=1) →
        2^((n-2+1)/2) ≤ (supportOf c).card*(1+n+n.choose 2) ∧
          ∃ M∈supportOf c, n≤M.toLeft.card+2 := by
  let n := w-prefixLength w
  let m := w/2
  let N := 1+w+2*m
  obtain ⟨W,ne,sz,all⟩ := masked_affine w hw
  let rows := listWords W
  let C := BalancedWitness.listBit rows
  obtain ⟨cost,actual,half,spectrum,flats,rank⟩ := BalancedWitness.simultaneous rows m
  have rowCount : rows.length=W.card := by simp [rows,listWords]
  rw [rowCount] at cost
  have big : W.card*(4*w+4)≤2*w^3*(4*w+4) := Nat.mul_le_mul_right _ sz
  have boundCost : (BalancedWitness.program rows m).length ≤ 2*w^3*(4*w+4)+4*m+5 :=
    cost.trans (Nat.add_le_add_right (Nat.add_le_add_right big _) _)
  refine ⟨W,ne,sz,boundCost,actual,half,spectrum,flats,rank,?_⟩
  intro E a c cp
  obtain ⟨p,origin,e,q,maps⟩ := chart E
  let P := origin.map (Function.Embedding.inl : Fin N ↪ Fin N⊕Fin a)
  let c' := sliced c (retain p) P
  have projected (z : Finset (Fin w)) (maskOn : anf q.val z≠0) :
      (∃ y : Finset (Fin a), anf c' (z.disjSum y)≠0) ↔ (relabel e.symm).symm z∈W := by
    let v := E (WitnessSampling.coordinates N (WitnessPivots.pinned p origin z))
    have zero : phaseValue v=0 := zero_background ((maps z).2 ▸ maskOn)
    have sub : BalancedWitness.value C v=C v.1 := by
      change v.2.2+(C v.1+dot v.2.1.1 v.2.1.2)=C v.1
      change v.2.2+dot v.2.1.1 v.2.1.2=0 at zero
      linear_combination zero
    have same (y : Finset (Fin a)) : anf c' (z.disjSum y) = anf c ((WitnessPivots.pinned p origin z).disjSum y) :=
      retained_eval p origin c z y
    simp_rw [same]
    rw [cp]
    change BalancedWitness.value C v = 1 ↔ _
    rw [sub,listBit_one W v.1,(maps z).1]
    rfl
  obtain ⟨bound,s,hs,deg⟩ := all e.symm q a c' projected
  obtain ⟨M,hm,large⟩ := original_degree c p P hs
  exact ⟨bound.trans (Nat.mul_le_mul_right _ (size_mono c (retain p) P)),M,hm,deg.trans (Nat.add_le_add_right large _)⟩

end Paper7.NormalBarrier.WitnessThickness

#print axioms Paper7.NormalBarrier.WitnessThickness.chart
#print axioms Paper7.NormalBarrier.WitnessThickness.nb2c_half
