import Paper7.AlgebraPadicCompact
import Paper7.AlgebraCircuitTopology

/-! The exact half of N7. The assumptions quantify over actual rational
binary circuits, rational numbers whose denominators are odd, and valuations
of the scalar constants used by those circuits. -/

namespace Paper7.NativeTopology

open BalancedFactors SharedCircuit MvPolynomial NativeCompact
open scoped BigOperators

noncomputable def bareOutput {K : Type} [Field K] {m n : ℕ} (p : Program (Node (Bare m K)) n)
    (out : Ref (Bare m K) n) : MvPolynomial (Fin m) K :=
  out.value (Sum.elim MvPolynomial.X MvPolynomial.C) (p.run (Node.value (Sum.elim MvPolynomial.X MvPolynomial.C)))

def Congruent (a b : ℚ) (p : ℕ) : Prop := ∃u : ℚ,¬2∣u.den ∧ a-b=(2:ℚ)^p*u

theorem norm_congruent {a b : ℚ} {p : ℕ} (h : Congruent a b p) :
    ‖(a:ℚ_[2])-(b:ℚ_[2])‖≤(1/2:ℝ)^p := by
  obtain ⟨u,hu,he⟩ := h
  have eqn := congrArg (algebraMap ℚ ℚ_[2]) he
  push_cast at eqn
  change (a:ℚ_[2])-(b:ℚ_[2])=(2:ℚ_[2])^p*(u:ℚ_[2]) at eqn
  rw [eqn,norm_mul,norm_pow]
  have h2 : ‖(2:ℚ_[2])‖=1/2 := by simpa [one_div] using (Padic.norm_p (p:=2))
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) (Padic.norm_rat_le_one hu)

theorem bounded_norm (B : ℕ) {a : ℚ} (lower : -(B:ℤ)≤padicValRat 2 a) :
    ‖(a:ℚ_[2])‖≤(2:ℝ)^B := by
  by_cases h : a=0
  · simp [h]
  · rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h : (a:ℚ_[2])≠0),Padic.valuation_ratCast]
    apply (zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (show -padicValRat 2 a≤B by omega)).trans_eq
    simp

private theorem rational_eval {I : Type} {K : Type} [Field K] [CharZero K]
    (t : I → ℚ) (P : MvPolynomial I ℚ) :
    aeval (fun i => (t i:K)) P=((aeval t P:ℚ):K) := by
  change _=(algebraMap ℚ K) (aeval t P)
  rw [map_aeval]
  rfl

/-- The original precision-uniform hypothesis. Parameters not occupied by
a scalar are padded by zero, which always satisfies the lower bound. -/
def Approximates {J : Type} (m T B : ℕ) (u : J→(Fin m→₀ℕ)) (z : J→ℚ) : Prop :=
  ∀p : ℕ,∃ (q : ℕ) (_ : p≤q) (n : ℕ) (_ : n≤T) (P : Program (Node (Bare m ℚ)) n) (out : Ref (Bare m ℚ) n),
    (∀j,-(B:ℤ)≤padicValRat 2 (paramsOf P out j)) ∧
    ∀j,Congruent (coeff (u j) (bareOutput P out)) (z j) q

/-- Selected output coordinates have an exact complex circuit, of the same
binary gate size, for every single fixed input width and gate budget. The
coordinates may include every monomial degree simultaneously. -/
theorem exact_coordinates {J : Type} (m T B : ℕ) (u : J→(Fin m→₀ℕ)) (z : J→ℚ) (supply : Approximates m T B u z) :
    ∃ (n : ℕ) (_ : n≤T) (P : Program (Node (Bare m ℂ)) n) (out : Ref (Bare m ℂ) n),
      ∀j,coeff (u j) (bareOutput P out)=(z j:ℂ) := by
  classical
  let good (g : Shapes m T) (p : ℕ) := ∃x : Slot g.1.val → ℚ_[2], (∀i,‖x i‖≤(2:ℝ)^B) ∧
    ∀j,‖aeval x (parameter g.2 (u j))-(z j:ℚ_[2])‖ ≤ (1/2:ℝ)^p
  have lower (g : Shapes m T) (p q : ℕ) (hpq : p≤q) (hh : good g q) : good g p := by
    obtain ⟨x,hx,hr⟩ := hh
    exact ⟨x,hx,fun j => (hr j).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hpq)⟩
  have coarse (p : ℕ) : ∃g,good g p := by
    obtain ⟨q,hpq,n,hn,P,out,hb,he⟩ := supply p
    let g : Shapes m T := ⟨⟨n,by omega⟩,shapeOf P out⟩
    let t := paramsOf P out
    refine ⟨g,lower g p q hpq ⟨(fun i => (t i:ℚ_[2])),fun i => bounded_norm B (hb i),?_⟩⟩
    intro j
    rw [rational_eval,parameter_eval]
    have hr : polynomial g.2 t=bareOutput P out := freeze P out X C
    rw [hr]
    exact norm_congruent (he j)
  obtain ⟨g,hg⟩ := fixed_topology good lower coarse
  obtain ⟨x,_,h⟩ := compact_limit (fun j => parameter g.2 (u j)) z ((2:ℝ)^B) hg
  obtain ⟨c,hc⟩ := complex_descent (fun j => parameter g.2 (u j)) z x h
  let pg := instantiate g.2 c
  refine ⟨g.1.val,by have := g.1.isLt; omega,pg.1,pg.2,fun j => ?_⟩
  have hr : bareOutput pg.1 pg.2=polynomial g.2 c := instantiate_run _ _ X C
  rw [hr,←parameter_eval]
  exact hc j

theorem exact_polynomial (m T B : ℕ) (Z : MvPolynomial (Fin m) ℚ)
    (supply : Approximates m T B id (fun u => coeff u Z)) :
    ∃ (n : ℕ) (_ : n≤T) (P : Program (Node (Bare m ℂ)) n) (out : Ref (Bare m ℂ) n),
      bareOutput P out=map (algebraMap ℚ ℂ) Z := by
  obtain ⟨n,hn,P,out,h⟩ := exact_coordinates _ _ _ _ _ supply
  exact ⟨n,hn,P,out,by ext u; rw [coeff_map]; exact h u⟩

#print axioms norm_congruent
#print axioms bounded_norm
#print axioms exact_coordinates
#print axioms exact_polynomial

end Paper7.NativeTopology
