import Paper7.NormalBarrierBalancedWitnessSchedule
import Paper7.NormalBarrierBalancedWitnessMask
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum

/-! The explicit-list thickness theorem in NB2b. The single W is chosen
before the affine automorphism and before the auxiliary dimension or its
relation. The circuit, support cardinality and original-coordinate partial
degree all refer to those same variables. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessThickness

open QuadraticVerifier WitnessSampling TruthComposition SharedCircuit
open scoped BigOperators Classical
variable {I Y : Type*} [DecidableEq I] [Fintype I] [DecidableEq Y] [Fintype Y]

def listWords (W : Finset (Finset (Fin w))) : List (Minimax.Word w) :=
  W.toList.map (setWord w)

def circuit (W : Finset (Finset (Fin w))) : Circuit (Fin w) :=
  ofExpr (ProductCircuit.dnf id (listWords W))

theorem list_eval (W : Finset (Finset (Fin w))) (x : Finset (Fin w)) :
    (circuit W).eval (setWord w x) = true ↔ x∈W := by
  rw [circuit,ofExpr_eval,ProductCircuit.dnf_value]
  simp [listWords]

theorem list_cost (W : Finset (Finset (Fin w))) :
    (circuit W).length ≤ W.card*(4*w+4)+1 := by
  rw [circuit,ofExpr_length]
  simpa only [listWords,List.length_map,Finset.length_toList] using ProductCircuit.dnf_cost id (listWords W)

omit [Fintype Y] in
theorem pin_eq (A j k : Finset I) (hj : j⊆Aᶜ) (y : Finset Y) :
    ((k.map .inl ∪ (j.map .inl \ A.map .inl)) ∪ y.map .inr) = (j∪k).disjSum y := by
  have dis : Disjoint j A := Finset.disjoint_left.mpr (fun _ h => Finset.mem_compl.mp (hj h))
  have dm : Disjoint (j.map (Function.Embedding.inl : I ↪ I ⊕ Y)) (A.map .inl) :=
    (Finset.disjoint_map _).mpr dis
  rw [Finset.sdiff_eq_self_of_disjoint dm,←Finset.map_union,Finset.union_comm k j]
  ext (x | x) <;> simp

theorem projection (c : WitnessPins.Coeff (I ⊕ Y)) (A j k : Finset I) (hj : j⊆Aᶜ) :
    (∃ Z ⊆ (Finset.univ : Finset Y).map .inr,
      anf c ((k.map .inl ∪ (j.map .inl \ A.map .inl)) ∪ Z) ≠ 0) ↔
      ∃ y : Finset Y, anf c ((j∪k).disjSum y) ≠ 0 := by
  constructor
  · rintro ⟨Z,sub,cy⟩
    obtain ⟨y,_,rfl⟩ := Finset.subset_map_iff.mp sub
    exact ⟨y,by rwa [pin_eq A j k hj y] at cy⟩
  · rintro ⟨y,cy⟩
    exact ⟨y.map .inr,Finset.map_subset_map.mpr (Finset.subset_univ y),by rwa [pin_eq A j k hj y]⟩

theorem plain_chart (A j s : Finset I) (hj : j ⊆ Aᶜ) (hs : s ⊆ A)
    (zeros : A.card ≤ 2*(A.card-s.card)) (c : WitnessPins.Coeff (I ⊕ Y))
    (pr : ∀ k ⊆ A, (∃ y : Finset Y, anf c ((j∪k).disjSum y) ≠ 0) ↔ k=s) :
    2^((A.card+1)/2) ≤ (supportOf c).card ∧ ∃ M ∈ supportOf c, A ⊆ M.toLeft := by
  have p : ∀ B ⊆ A.map .inl, (∃ Z ⊆ (Finset.univ : Finset Y).map .inr,
      anf c ((B ∪ (j.map .inl \ A.map .inl)) ∪ Z) ≠ 0) ↔ B=s.map .inl := by
    intro B hB
    obtain ⟨k,hk,rfl⟩ := Finset.subset_map_iff.mp hB
    rw [projection c A j k hj]
    simpa only [Finset.map_inj] using pr k hk
  obtain ⟨size,M,hm,full⟩ := WitnessPins.existential_lower c
    (A.map .inl) (j.map .inl) ((Finset.univ : Finset Y).map .inr) (s.map .inl)
    (Finset.map_subset_map.mpr hs) (Finset.disjoint_map_inl_map_inr _ _) p
  simp only [Finset.card_map] at size
  exact ⟨(Nat.pow_le_pow_right (by decide : 0<2) (show (A.card+1)/2 ≤ A.card-s.card by omega)).trans size,
    M,hm,Finset.map_inl_subset_iff_subset_toLeft.mp full⟩

/-- Every affine relabeling and every finite auxiliary relation, using exactly
existential projection on the original coordinates and allowing arbitrary
extension multiplicities. The same nonempty W has an actual list DNF circuit. -/
theorem nb2b (w : ℕ) (hw : 256≤w) :
    let n := w-prefixLength w
    ∃ W : Finset (Finset (Fin w)), W.Nonempty ∧ W.card≤2*w^3 ∧
      (circuit W).length ≤ 2*w^3*(4*w+4)+1 ∧
      (∀ x, (circuit W).eval (setWord w x)=true ↔ x∈W) ∧
      ∀ (e : WitnessSampling.Affine w) (a : ℕ) (c : WitnessPins.Coeff (Fin w ⊕ Fin a)),
        (∀ z, (∃ y : Finset (Fin a), anf c (z.disjSum y)≠0) ↔ (relabel e).symm z∈W) →
        2^((n+1)/2) ≤ (supportOf c).card ∧ ∃ M ∈ supportOf c, n≤M.toLeft.card := by
  let A := suffix w (schedule w hw).1
  obtain ⟨W,ne,size,all,_⟩ := affine_joint_buckets w hw
  refine ⟨W,ne,size,(list_cost W).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _),list_eval W,?_⟩
  intro e a c cp
  obtain ⟨j,hj,s,hs,zeros,one⟩ := all e
  obtain ⟨bound,M,hm,inc⟩ := plain_chart A j s hj hs zeros c
    (fun k hk => (cp (j∪k)).trans (one k hk))
  have cards : A.card = w-prefixLength w := (suffix_counts w (schedule w hw).1).2
  exact ⟨cards ▸ bound,M,hm,cards ▸ Finset.card_le_card inc⟩

end Paper7.NormalBarrier.WitnessThickness

#print axioms Paper7.NormalBarrier.WitnessThickness.nb2b
