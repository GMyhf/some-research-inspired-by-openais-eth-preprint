import Paper7.SoftPolynomial
import Paper7.HamiltonianFamily

/-! M3 with the actual Hamiltonian family, the actual parsimonious CNF,
and the unique full finite-grid interpolant. All literal weights are
independent before the stated substitutions. -/

namespace Paper7.HamiltonianSoft

open MvPolynomial HamiltonianVerifier HamiltonianWitness HamiltonianCNF
open scoped BigOperators Classical

variable {E : Type} [Fintype E] [DecidableEq E] {N k : ℕ}
variable {R : Type*} [CommRing R]

noncomputable def soft (src dst : E → Fin N) : MvPolynomial E R :=
  SoftPolynomial.family (HamiltonianFamily.family src dst) (fun e => 1-X e)

noncomputable def hard (src dst : E → Fin N) : MvPolynomial E R :=
  ∑ c∈HamiltonianFamily.family src dst, ∏ e∈c, X e

theorem soft_component (src dst : E → Fin N) :
    homogeneousComponent N (soft (R:=R) src dst)=hard src dst := by
  apply SoftPolynomial.family_component _ N (HamiltonianFamily.family_card src dst)
  intro e
  simp

theorem soft_multiaffine (src dst : E → Fin N) (e : E) :
    (soft (R:=R) src dst).degreeOf e≤1 := by
  apply SoftPolynomial.family_degree _ _ 1 le_rfl
  intro i j
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI := hR
    rw [Subsingleton.elim (1-X i : MvPolynomial E R) 0]
    simp
  letI := hR
  apply (degreeOf_sub_le _ _ _).trans
  apply max_le
  · rw [← C_1,degreeOf_C]; exact Nat.zero_le _
  · simp [degreeOf_X,eq_comm]

theorem hard_weight (src dst : E → Fin N) (x : E → R) :
    eval x (hard (R:=R) src dst)=
      ∑ z : CycleSet src dst, ∏ e, if z.val.val e then x e else 1 := by
  simp only [hard,map_sum,map_prod,eval_X]
  exact HamiltonianFamily.family_polynomial src dst x

theorem literal_weights (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (hk : N≤2^k) (U : E → Bool → R) :
    (∑ y : {y : Clones src dst out incoming root edges k → Bool //
        DefinitionalCNF.Holds (formula src dst out incoming root edges k) y},
      ∏ e, U e (y.val (edgeRoot src dst out incoming root edges k e)))=
    ∑ z : CycleSet src dst, ∏ e, U e (z.val.val e) := by
  let p := compile (k:=k) src dst out incoming root edges
  trans ∑ v : {v : Variables src dst out incoming root edges k → Bool //
      DefinitionalCNF.Holds (base src dst out incoming root edges k) v},
    ∏ e, U e (v.val (.inl (.inl e)))
  · exact CNFCloning.weighted_parsimonious (base src dst out incoming root edges k)
      (fun v => ∏ e, U e (v (.inl (.inl e))))
  · trans ∑ x : Accepted src dst out incoming root edges k, ∏ e, U e (edge x.val e)
    · let eqv : {v : Variables src dst out incoming root edges k → Bool //
          DefinitionalCNF.Holds (base src dst out incoming root edges k) v} ≃
          Accepted src dst out incoming root edges k := TruthCNF.solutionEquiv p.body p.output
      exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)
    · exact weighted_verifier src dst out incoming root edges hE hout hin hk
        (fun z => ∏ e, U e (z e))

theorem soft_sum (src dst : E → Fin N) :
    soft (R:=R) src dst=
      ∑ z : CycleSet src dst, ∏ e, if z.val.val e then X e else 1-X e := by
  rw [soft,SoftPolynomial.family,HamiltonianFamily.sum_family]
  apply Finset.sum_congr rfl
  intro z _
  rw [SoftPolynomial.term]
  have h := Finset.prod_mul_prod_compl (HamiltonianFamily.selected z.val.val)
    (fun e => if z.val.val e then (X e : MvPolynomial E R) else 1-X e)
  rw [Finset.compl_eq_univ_sdiff] at h
  rw [← h]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro e he
    have hz := (Finset.mem_filter.mp he).2
    simp [hz]
  · apply Finset.prod_congr rfl
    intro e he
    have hz : z.val.val e≠true := by simpa [HamiltonianFamily.selected] using (Finset.mem_sdiff.mp he).2
    simp [hz]

variable {F : Type*} [Field F]

theorem boolean_value (src dst : E → Fin N) (z : E → Bool) :
    eval (fun e => if z e then (1:F) else 0) (soft src dst)=
      if HamiltonianFamily.selected z∈HamiltonianFamily.family src dst then 1 else 0 := by
  let x : E → F := fun e => if z e then 1 else 0
  have ha (e : E) : eval x (1-X e)=if x e=0 then 1 else 0 := by
    cases he : z e <;> simp [x,he]
  have hs : SoftPolynomial.nonzeroSupport x=HamiltonianFamily.selected z := by
    ext e
    cases he : z e <;> simp [SoftPolynomial.nonzeroSupport,HamiltonianFamily.selected,x,he]
  have hp : (∏ e∈HamiltonianFamily.selected z, x e)=1 := by
    apply Finset.prod_eq_one
    intro e he
    simp only [HamiltonianFamily.selected,Finset.mem_filter,Finset.mem_univ,true_and] at he
    simp [x,he]
  change eval x (SoftPolynomial.family (HamiltonianFamily.family src dst) (fun e => 1-X e))=_
  rw [SoftPolynomial.family_value _ _ x ha,hs,hp]

theorem boolean_unique (src dst : E → Fin N) (P : MvPolynomial E F)
    (hd : ∀ e, P.degreeOf e≤1)
    (hv : ∀ z : E → Bool, eval (fun e => if z e then (1:F) else 0) P=
      if HamiltonianFamily.selected z∈HamiltonianFamily.family src dst then 1 else 0) :
    P=soft src dst := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (P-soft src dst) (fun _ => {0,1})
  · intro e
    have hh := (degreeOf_sub_le e P (soft src dst)).trans (max_le (hd e) (soft_multiaffine src dst e))
    simpa using Nat.lt_succ_of_le hh
  · intro x hx
    let z : E → Bool := fun e => decide (x e=1)
    have he : (fun e => if z e then (1:F) else 0)=x := by
      funext e
      have hh := hx e
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with hh | hh <;> simp [z,hh]
    rw [map_sub,← he,hv z,boolean_value,sub_self]

noncomputable def grid (src dst : E → Fin N) (S : Finset F) : MvPolynomial E F :=
  SoftPolynomial.family (HamiltonianFamily.family src dst) (SoftPolynomial.zeroIndicator S)

theorem grid_component (src dst : E → Fin N) (S : Finset F) :
    homogeneousComponent N (grid src dst S)=hard src dst :=
  SoftPolynomial.family_component _ N (HamiltonianFamily.family_card src dst)
    (SoftPolynomial.zeroIndicator S) (SoftPolynomial.zeroIndicator_zero S)

theorem grid_canonical (src dst : E → Fin N) (S : Finset F)
    (hzero : (0:F)∈S) (hcard : 2≤S.card) :
    (∀ e, (grid src dst S).degreeOf e<S.card) ∧
    (∀ x : E → F, (∀ e, x e∈S) → eval x (grid src dst S)=
      if SoftPolynomial.nonzeroSupport x∈HamiltonianFamily.family src dst then
        ∏ e∈SoftPolynomial.nonzeroSupport x, x e else 0) ∧
    (∀ P : MvPolynomial E F, (∀ e, P.degreeOf e<S.card) →
      (∀ x : E → F, (∀ e, x e∈S) → eval x P=
        if SoftPolynomial.nonzeroSupport x∈HamiltonianFamily.family src dst then
          ∏ e∈SoftPolynomial.nonzeroSupport x, x e else 0) → P=grid src dst S) :=
  SoftPolynomial.full_grid S hzero hcard (HamiltonianFamily.family src dst)

#print axioms soft_component
#print axioms soft_multiaffine
#print axioms literal_weights
#print axioms soft_sum
#print axioms boolean_value
#print axioms boolean_unique
#print axioms grid_component
#print axioms grid_canonical

end Paper7.HamiltonianSoft
