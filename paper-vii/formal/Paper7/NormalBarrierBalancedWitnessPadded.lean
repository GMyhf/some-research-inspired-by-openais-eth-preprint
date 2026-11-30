import Paper7.NormalBarrierBalancedWitnessSparseGeometry

/-! The second common counterexample in NB2c: the same explicit list is
tested at u+v. Its circuit, witness count, spectrum, accepting flats,
quotient rank, affine thickness and original-coordinate partial degree
are certified together. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessSparse
open QuadraticVerifier WitnessSampling WitnessPivots WitnessRestriction WitnessThickness TruthComposition
open scoped BigOperators Classical

def test (i : Fin w) (b : Bool) : Circuit (Fin w ⊕ Fin w) :=
  combine (fun x y => decide (Bool.xor x y=b)) (BalancedWitness.variableGate (.inl i))
    (BalancedWitness.variableGate (.inr i))

def row (u : Minimax.Word w) : Circuit (Fin w ⊕ Fin w) :=
  all (List.ofFn (fun i => test i (u i)))

def program : List (Minimax.Word w) → Circuit (Fin w ⊕ Fin w)
  | [] => constant false
  | u::xs => combine (· || ·) (row u) (program xs)

def addBits (x : Fin w ⊕ Fin w → Bool) : Minimax.Word w := fun i => Bool.xor (x (.inl i)) (x (.inr i))

theorem row_eval (u : Minimax.Word w) (x : Fin w ⊕ Fin w → Bool) : (row u).eval x=true ↔ addBits x=u := by
  rw [row,all_eval]
  constructor
  · intro h; funext i
    have eq := h (test i (u i)) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa only [test,combine_eval,decide_eq_true_eq] using eq
  · intro eq t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    rw [test,combine_eval,decide_eq_true_eq]
    exact congrFun eq i

theorem prog_eval (xs : List (Minimax.Word w)) (x : Fin w ⊕ Fin w → Bool) :
    (program xs).eval x=true ↔ addBits x∈xs := by
  induction xs with
  | nil => simp [program,constant,Circuit.eval,SharedCircuit.Program.run,TruthCNF.Gate.value]
  | cons u us ih => simp [program,combine_eval,row_eval,ih]

theorem row_length (u : Minimax.Word w) : (row u).length=4*w+1 := by
  have size (i : Fin w) : (test i (u i)).length=3 := by rw [test,combine_length]; rfl
  rw [row,all_length,List.map_ofFn,List.length_ofFn]
  simp only [Function.comp_apply,size,List.sum_ofFn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

theorem prog_length (xs : List (Minimax.Word w)) : (program xs).length=xs.length*(4*w+2)+1 := by
  induction xs with
  | nil => simp [program,constant]
  | cons u us ih => rw [program,combine_length,row_length,ih,List.length_cons]; ring

def pairCoords (x : Fin w ⊕ Fin w → Bool) : X w × X w :=
  (BalancedWitness.wordField w (x ∘ Sum.inl), BalancedWitness.wordField w (x ∘ Sum.inr))

theorem circuit_agrees (W : Finset (Finset (Fin w))) (x : Fin w ⊕ Fin w → Bool) :
    (program (listWords W)).eval x=raw W (pairCoords x) := by
  have add : BalancedWitness.wordField w (addBits x)=(pairCoords x).1+(pairCoords x).2 := by
    ext i
    change BalancedWitness.bitEquiv (Bool.xor (x (.inl i)) (x (.inr i))) =
      BalancedWitness.bitEquiv (x (.inl i))+BalancedWitness.bitEquiv (x (.inr i))
    cases x (.inl i) <;> cases x (.inr i) <;> decide
  apply Bool.eq_iff_iff.mpr
  rw [prog_eval,raw,decide_eq_true_eq,←add]
  change addBits x∈W.toList.map (setWord w) ↔
    (setWord w).symm ((BalancedWitness.wordField w).symm ((BalancedWitness.wordField w) (addBits x)))∈W
  rw [Equiv.symm_apply_apply]
  constructor
  · rintro h; obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
    rw [←eq,Equiv.symm_apply_apply]; simpa using hu
  · rintro h; exact List.mem_map.mpr ⟨_,Finset.mem_toList.mpr h,Equiv.apply_symm_apply _ _⟩

def sumMap (w : ℕ) : X w × X w →ₗ[F] X w where
  toFun t := t.1+t.2
  map_add' a b := by change (a.1+b.1)+(a.2+b.2)=(a.1+a.2)+(b.1+b.2); abel
  map_smul' a b := (smul_add ..).symm

theorem sum_chart (E : Frame w) :
    ∃ (p : Fin w ↪ Fin (2*w)) (e : WitnessSampling.Affine w), ∀ z,
      (sumMap w) (E (WitnessSampling.coordinates (2*w) (WitnessPivots.pinned p ∅ z))) =
        e (WitnessSampling.coordinates w z) := by
  let L := (sumMap w).comp E.linear.toLinearMap
  have onto : Function.Surjective L := by
    intro x
    obtain ⟨u,hu⟩ := E.linear.surjective (x,0)
    exact ⟨u,by change sumMap w (E.linear u)=x; rw [hu]; exact add_zero _⟩
  obtain ⟨p,U,he⟩ := full_minor L onto
  let e := U.toAffineEquiv.trans (AffineEquiv.vaddConst F (sumMap w (E 0)))
  refine ⟨p,e,?_⟩
  intro z
  have zero : WitnessSampling.coordinates (2*w) ((∅ : Finset (Fin (2*w))) \ freeSet p)=0 := by
    ext i; simp [coordinates_apply]
  rw [pinned_coordinates,zero]
  change sumMap w (E (insertLinear p (WitnessSampling.coordinates w z)+0)) = _
  have eq : E (insertLinear p (WitnessSampling.coordinates w z)+0) =
      E.linear (insertLinear p (WitnessSampling.coordinates w z))+E 0 := E.map_vadd 0 _
  rw [eq,map_add]
  change L (insertLinear p (WitnessSampling.coordinates w z))+_ = U (WitnessSampling.coordinates w z)+_
  rw [he]

theorem nb2c_padded (w : ℕ) (hw : 256≤w) :
    let n := w-prefixLength w
    ∃ W : Finset (Finset (Fin w)), W.Nonempty ∧ W.card≤2*w^3 ∧
      (program (listWords W)).length ≤ 2*w^3*(4*w+2)+1 ∧
      (∀ x, (program (listWords W)).eval x = raw W (pairCoords x)) ∧
      ∀ E : Frame w, let C := bit W E
      TraceSlices.accepted C=2^w*W.card ∧ 2^w≤W.card*(TraceSlices.spectrum C).card ∧
      (∀ (A : AffineSubspace F (X (2*w))), (A : Set (X (2*w))).Nonempty →
        (∀ z∈A, C z=true) → 2^w≤W.card*2^(Module.finrank F (X (2*w) ⧸ A.direction))) ∧
      (∀ (r : ℕ) (L : X (2*w) →ₗ[F] X r) (g : X r → Bool),
        (∀ z, C z=g (L z)) → 2^w≤W.card*2^r) ∧
      ∀ (a : ℕ) (c : WitnessPins.Coeff (Fin (2*w) ⊕ Fin a)),
        (∀ z : Finset (Fin (2*w)), (∃ y : Finset (Fin a), anf c (z.disjSum y)≠0) ↔
          C (WitnessSampling.coordinates (2*w) z)=true) →
        2^((n+1)/2) ≤ (supportOf c).card ∧ ∃ M∈supportOf c, n≤M.toLeft.card := by
  obtain ⟨W,ne,size,_,_,thick⟩ := nb2b w hw
  have cost : (program (listWords W)).length ≤ 2*w^3*(4*w+2)+1 := by
    rw [prog_length,show (listWords W).length = W.card from by simp [listWords]]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _
  refine ⟨W,ne,size,cost,circuit_agrees W,?_⟩
  intro E
  obtain ⟨cnt,spectrum,flat,rank⟩ := limits W ne E
  refine ⟨cnt,spectrum,flat,rank,?_⟩
  intro a c cp
  obtain ⟨p,e,chart⟩ := sum_chart E
  let P := (∅ : Finset (Fin (2*w))).map (Function.Embedding.inl : Fin (2*w) ↪ Fin (2*w)⊕Fin a)
  let c' := sliced c (retain p) P
  have pr (z : Finset (Fin w)) : (∃ y : Finset (Fin a), anf c' (z.disjSum y)≠0) ↔ (relabel e.symm).symm z∈W := by
    have same (y : Finset (Fin a)) : anf c' (z.disjSum y)=anf c ((WitnessPivots.pinned p ∅ z).disjSum y) :=
      retained_eval p ∅ c z y
    simp_rw [same]
    rw [cp,bit,raw,decide_eq_true_eq]
    change (WitnessSampling.coordinates w).symm (sumMap w _)∈W ↔ _
    rw [chart]
    rfl
  obtain ⟨bound,s,hs,deg⟩ := thick e.symm a c' pr
  obtain ⟨M,hm,large⟩ := original_degree c p P hs
  exact ⟨bound.trans (size_mono c (retain p) P),M,hm,deg.trans large⟩

end Paper7.NormalBarrier.WitnessSparse

#print axioms Paper7.NormalBarrier.WitnessSparse.nb2c_padded
