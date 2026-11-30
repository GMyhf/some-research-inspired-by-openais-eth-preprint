import Paper7.PortSymbolic
import Paper7.WeightedInjection

set_option maxHeartbeats 1600000

namespace Paper7.PortWeightDegree

open MvPolynomial PortPolynomial DefinitionalCNF
open scoped BigOperators Classical

variable {A V J E R S : Type} [Fintype A] [Fintype V] [Fintype E] [CommRing R] [CommRing S]

noncomputable def budget (mark : A → V) (put : A → J) (j : J) (v : V) : ℕ :=
  if ∃ a,put a=j ∧ mark a=v then 1 else 0

theorem budget_sum (mark : A → V) (put : A → J) (hp : Function.Injective put) (j : J) :
    (∑ v,budget mark put j v)≤1 := by
  by_cases h : ∃ a,put a=j
  · obtain ⟨a,ha⟩ := h
    have hh (v : V) : (∃ b,put b=j ∧ mark b=v) ↔ mark a=v := by
      constructor
      · rintro ⟨b,hb,hv⟩
        have he := hp (hb.trans ha.symm)
        simpa [he] using hv
      · intro hv; exact ⟨a,ha,hv⟩
    simp [budget,hh]
  · have hh (v : V) : ¬∃ a,put a=j ∧ mark a=v := fun ⟨a,ha,_⟩ => h ⟨a,ha⟩
    simp [budget,hh]

omit [Fintype V] in
theorem weights (mark : A → V) (put : A → J) (j : J) (v : V) (b : Bool) :
    (WeightedInjection.weights mark (fun a => (X (put a) : MvPolynomial J R)) v b).degreeOf j≤
      budget mark put j v := by
  unfold WeightedInjection.weights
  split_ifs with h hb
  · apply (BooleanSelectors.variable_degree j (put h.choose)).trans
    by_cases he : put h.choose=j
    · have hh : ∃ a,put a=j ∧ mark a=v := ⟨h.choose,he,h.choose_spec⟩
      simp [he,budget,hh]
    · simp [he]
  · simpa only [← C_1,degreeOf_C] using Nat.zero_le (budget mark put j v)
  · simpa only [← C_1,degreeOf_C] using Nat.zero_le (budget mark put j v)

omit [Fintype V] in
theorem copy (owner : E → V) (mark : A → V) (put : A → J) (j : J)
    (v : V) (x : Port owner v → Bool) :
    (WireCopies.table owner (WeightedInjection.weights mark (fun a => (X (put a) : MvPolynomial J R))) v x).degreeOf j≤
      budget mark put j v := by
  rw [WireCopies.table]
  apply (degreeOf_sum_le j Finset.univ _).trans
  apply Finset.sup_le
  intro b _
  split_ifs
  · exact weights mark put j v b
  · simp

theorem sign_degree {I : Type} [Fintype I] (u : I → Bool) (j : J) :
    (BooleanTop.sign (R:=MvPolynomial J R) u).degreeOf j=0 := by
  have h : BooleanTop.sign (R:=MvPolynomial J R) u=C (BooleanTop.sign (R:=R) u) := by
    simp only [BooleanTop.sign,map_prod,apply_ite,map_one,map_neg]
  rw [h,degreeOf_C]

theorem mapped_degree (f : R →+* S) (P : MvPolynomial J R) (j : J) :
    (map f P).degreeOf j≤P.degreeOf j := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf j (support_map_subset f P hd)

omit [Fintype V] in
theorem factor (q : R →+* MvPolynomial J S) (owner : E → V) (v : V)
    (T : (Port owner v → Bool) → R) (basis : E → Bool → R) (j : J) (B : ℕ)
    (ht : ∀ x,(q (T x)).degreeOf j≤B) (hb : ∀ e b,(q (basis e b)).degreeOf j=0) :
    (q (PortExpansion.localFactor owner v T basis)).degreeOf j≤B := by
  simp only [PortExpansion.localFactor,map_sum,map_mul,map_prod]
  apply (degreeOf_sum_le j Finset.univ _).trans
  apply Finset.sup_le
  intro b _
  apply (degreeOf_mul_le ..).trans
  have hh := degreeOf_prod_le j Finset.univ (fun e : Port owner v => q (basis e.val (b e)))
  simp only [hb,Finset.sum_const_zero] at hh
  have htb := ht b
  omega

omit [Fintype E] in
theorem swapped_constant (P : MvPolynomial J R) (j : J) :
    ((commAlgEquiv R E J).toRingHom (C P)).degreeOf j≤P.degreeOf j := by
  change ((commAlgEquiv R E J) (C P)).degreeOf j≤_
  rw [commAlgEquiv_C]
  exact mapped_degree (C : R →+* MvPolynomial E R) P j

theorem side (q : R →+* MvPolynomial J S) (owner : E → V)
    (T : ∀ v,(Port owner v → Bool) → R) (basis : E → Bool → R) (j : J) (B : V → ℕ)
    (ht : ∀ v x,(q (T v x)).degreeOf j≤B v) (hb : ∀ e b,(q (basis e b)).degreeOf j=0) :
    (q (PortExpansion.side owner T basis)).degreeOf j≤∑ v,B v := by
  simp only [PortExpansion.side,map_prod]
  exact (degreeOf_prod_le j Finset.univ _).trans
    (Finset.sum_le_sum (fun v _ => factor q owner v (T v) basis j (B v) (ht v) hb))

variable (F : CNF V)

theorem boolean (mark : A → V) (put : A → J) (hp : Function.Injective put) (j : J) :
    ((commAlgEquiv R (CNFCloning.Position F) J)
      (CNFPortNetwork.polynomial F (WeightedInjection.weights mark
        (fun a => (X (put a) : MvPolynomial J R))))).degreeOf j≤1 := by
  let q := (commAlgEquiv R (CNFCloning.Position F) J).toRingHom
  have hb (e : CNFCloning.Position F) (b : Bool) :
      (q (if b then X e else 1-X e)).degreeOf j=0 := by
    cases b
    · have he : q (1-X e)=C (1-X e) := by simp [q]
      simp only [Bool.false_eq_true,if_false,he,degreeOf_C]
    · simp [q]
  change (q (CNFPortNetwork.polynomial F _)).degreeOf j≤1
  rw [CNFPortNetwork.polynomial,PortPolynomial.product,
    ← BooleanPortCircuit.boolean_side,← BooleanPortCircuit.boolean_side,map_mul]
  apply (degreeOf_mul_le ..).trans
  have hl := side q (CNFCloning.owner F)
    (fun v b => C (signedTable (CNFCloning.owner F)
      (WireCopies.table (CNFCloning.owner F) (WeightedInjection.weights mark (fun a => (X (put a) : MvPolynomial J R)))) v b))
    (fun e b => if b then X e else 1-X e) j (budget mark put j) ?_ hb
  · have hr := side q (CNFPortNetwork.clauseEnd F)
      (fun c b => C (CNFPortNetwork.clauseTable (R:=MvPolynomial J R) F c b))
      (fun e b => if b then X e else 1-X e) j (fun _ => 0) ?_ hb
    · have hs := budget_sum mark put hp j
      simp only [Finset.sum_const_zero] at hr
      omega
    · intro c b
      change (q (C (CNFPortNetwork.clauseTable (R:=MvPolynomial J R) F c b))).degreeOf j≤0
      unfold CNFPortNetwork.clauseTable
      split_ifs
      · simp only [map_one]
        simp only [← C_1,degreeOf_C,le_refl]
      · simp
  · intro v b
    apply (swapped_constant (E:=CNFCloning.Position F) _ j).trans
    rw [signedTable]
    exact (degreeOf_mul_le ..).trans (by
      rw [@sign_degree J R _ (Port (CNFCloning.owner F) v) (Subtype.fintype _) b j,zero_add]
      rw [WireCopies.table]
      apply (degreeOf_sum_le j Finset.univ _).trans
      apply Finset.sup_le
      intro a _
      split_ifs
      · exact weights mark put j v a
      · simp)

#print axioms budget_sum
#print axioms weights
#print axioms side
#print axioms boolean

end Paper7.PortWeightDegree
