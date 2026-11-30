import Paper7.MainJetDegree
import Paper7.MainHermiteAlgebra
import Mathlib.Algebra.Polynomial.BigOperators

/-! CORE of MAIN with arbitrary marks and with degree measured after multiplication
in the actual incidence coefficient algebra, including its nilpotents. -/

namespace Paper7.MainOrigin

open scoped BigOperators Polynomial
open Polynomial
variable {V I R : Type} [CommRing R]

theorem incidence_degree (Φ : MvPolynomial I R) (r : I→R[X]) (b : ℕ)
    (hb : ∀ i, (r i).natDegree≤b) :
    (MvPolynomial.eval₂Hom C r Φ).natDegree≤Φ.totalDegree*b := by
  classical
  conv_lhs => rw [← Φ.support_sum_monomial_coeff,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.eval₂Hom_monomial]
  apply (natDegree_C_mul_le _ _).trans
  unfold Finsupp.prod
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i∈s.support, s i*b := Finset.sum_le_sum (fun i _ => natDegree_pow_le_of_le _ (hb i))
    _ = (s.sum fun _ e => e)*b := by unfold Finsupp.sum; rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

variable [Fintype V] [DecidableEq V]

noncomputable def physical (Φ : MvPolynomial I R) (row : I→V→R[X]) (A : Finset V) : R[X] :=
  MvPolynomial.eval₂Hom C (fun i => ∑ v∈A, row i v) Φ

noncomputable def countPoly (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R) : R[X] :=
  ∑ A, C (mark A)*physical Φ row A

omit [DecidableEq V] in
theorem count_degree (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R)
    (b : ℕ) (hb : ∀ i v, (row i v).natDegree≤b) :
    (countPoly Φ row mark).natDegree≤Φ.totalDegree*b := by
  apply natDegree_sum_le_of_forall_le
  intro A _
  exact (natDegree_C_mul_le _ _).trans (incidence_degree _ _ b (fun i =>
      natDegree_sum_le_of_forall_le _ _ (fun v _ => hb i v)))

noncomputable def lifted (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R)
    (t : R) (A : Finset V) : MainJets.Nested V R :=
  C (MvPolynomial.C (mark A)) *
    MvPolynomial.eval₂Hom MainJets.constantMap (fun i => MainJets.argument (row i) t A) Φ

omit [DecidableEq V] in
theorem lifted_degree (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R)
    (t : R) (A : Finset V) : MainJets.Filtered (lifted Φ row mark t A) :=
  MainJets.filtered_mul (MainJets.filtered_const _) (MainJets.filtered_eval _ _ (fun i =>
    MainJets.argument_filtered (row i) t A))

theorem lifted_diagonal (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R)
    (t : R) (A : Finset V) :
    MainJets.evaluateAux A (lifted Φ row mark t A) = taylor t (C (mark A)*physical Φ row A) := by
  rw [lifted,map_mul,taylor_mul,taylor_C]
  congr 1
  · simp [MainJets.evaluateAux]
  · unfold physical
    induction Φ using MvPolynomial.induction_on with
    | C a => simp [MainJets.constantMap,MainJets.evaluateAux]
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,taylor_mul,hp,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',MainJets.argument_diagonal]

theorem jet_scan_at (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R)
    (t : R) (j q : ℕ) (hj : j≤q) :
    (taylor t (countPoly Φ row mark)).coeff j =
      ∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), ∑ D∈E.powerset,
        (-1:R)^D.card * ∑ A∈Finset.univ.filter (fun A : Finset V => E⊆A),
          (MainJets.evaluateAux (E \ D) (lifted Φ row mark t A)).coeff j := by
  rw [countPoly,map_sum,finset_sum_coeff]
  simp_rw [← lifted_diagonal]
  have hc (B : Finset V) (P : MainJets.Nested V R) : (MainJets.evaluateAux B P).coeff j=
      MvPolynomial.eval (MainDifferences.point B) (P.coeff j) := coeff_map _ _
  simp only [hc]
  exact
    (MainDifferences.summed (fun A => (lifted Φ row mark t A).coeff j) q
      (fun A => (lifted_degree Φ row mark t A j).trans hj))

theorem jet_scan (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R)
    (t : R) (j : ℕ) :
    (taylor t (countPoly Φ row mark)).coeff j =
      ∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤j), ∑ D∈E.powerset,
        (-1:R)^D.card * ∑ A∈Finset.univ.filter (fun A : Finset V => E⊆A),
          (MainJets.evaluateAux (E \ D) (lifted Φ row mark t A)).coeff j := jet_scan_at Φ row mark t j j le_rfl

theorem origin_restores (Φ : MvPolynomial I R) (row : I→V→R[X]) (mark : Finset V→R)
    (coord : I→V) (restore : ∀ i v, (row i v).eval 0 = if v=coord i then 1 else 0) :
    (countPoly Φ row mark).eval 0 =
      ∑ A, mark A * MvPolynomial.eval (fun i => MainDifferences.point A (coord i)) Φ := by
  classical
  rw [countPoly,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [eval_mul,eval_C]
  congr 1
  unfold physical
  change (evalRingHom 0) _ = _
  rw [MvPolynomial.map_eval₂Hom]
  have hr : (evalRingHom (0:R)).comp C = RingHom.id R := by ext; simp
  rw [hr]
  change MvPolynomial.eval₂Hom (RingHom.id R) _ Φ=MvPolynomial.eval₂Hom (RingHom.id R) _ Φ
  apply congrArg (fun r => MvPolynomial.eval₂Hom (RingHom.id R) r Φ)
  funext i
  simp [restore,MainDifferences.point]

theorem marked_reconstruction {T : Type} [Fintype T] [DecidableEq T] [Algebra ℚ R]
    (t : T→ℚ) (ht : Function.Injective t) (J b : ℕ) (Φ : MvPolynomial I R)
    (row : I→V→R[X]) (mark : Finset V→R) (coord : I→V)
    (restore : ∀ i v, (row i v).eval 0 = if v=coord i then 1 else 0)
    (hb : ∀ i v, (row i v).natDegree≤b) (capacity : Φ.totalDegree*b<Fintype.card T*J) :
    ∑ A, mark A * MvPolynomial.eval (fun i => MainDifferences.point A (coord i)) Φ =
      ∑ k, ∑ j : Fin J, algebraMap ℚ R (MainHermite.weight t ht J k j) *
        (∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤j.val), ∑ D∈E.powerset,
          (-1:R)^D.card * ∑ A∈Finset.univ.filter (fun A : Finset V => E⊆A),
            (MainJets.evaluateAux (E \ D) (lifted Φ row mark (algebraMap ℚ R (t k)) A)).coeff j.val) := by
  rw [← origin_restores Φ row mark coord restore,MainHermite.algebra_origin t ht J _ (by
    exact (degree_le_of_natDegree_le (count_degree Φ row mark b hb)).trans_lt (WithBot.coe_lt_coe.mpr capacity))]
  simp only [jet_scan]

end Paper7.MainOrigin

#print axioms Paper7.MainOrigin.incidence_degree
#print axioms Paper7.MainOrigin.origin_restores
#print axioms Paper7.MainOrigin.marked_reconstruction
