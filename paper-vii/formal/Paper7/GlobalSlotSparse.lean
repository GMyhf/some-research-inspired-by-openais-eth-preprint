import Paper7.GlobalSlotRecovery

/-! The public choice injects one scalar coordinate per slot. All other
coordinates are literally zero. Projection preserves every selected
monomial coefficient in the original file. -/
noncomputable section
namespace Paper7.GlobalSlot
open ProductContraction MvPolynomial Finset NumericalPrecision GlobalTaylor.Dyadic
open scoped Classical BigOperators
variable {J I F:Type} [Fintype J] [Field F]

def sparse (s:J↪I) (b:I→J) (h:J→ℕ) (u:J→Bool) (i:I):F:=
    if s (b i)=i then point h u (b i) else 0

omit [Fintype J] in
theorem projection (s:J↪I) (b:I→J) (h:J→ℕ) (u:J→Bool) (P:MvPolynomial I F):
    eval (point h u) (pinProject s b P)=eval (sparse s b h u) P:=by
  have e:(eval (point h u):MvPolynomial J F→+*F).comp (pinProject s b)=eval (sparse s b h u):=by
    apply ringHom_ext
    · intro c;simp [pinProject]
    · intro i;by_cases eq_:s (b i)=i <;>simp [pinProject,sparse,eq_]
  exact DFunLike.congr_fun e P

omit [Fintype J] in
theorem embedded_degree (s:J↪I) (m:J→₀ℕ):(m.embDomain s).degree=m.degree:=by
  simp only [Finsupp.degree,Finsupp.support_embDomain,sum_map,Finsupp.embDomain_apply]

theorem degree_ones:(ones J).degree=Fintype.card J:=by simp [Finsupp.degree_eq_sum]
def SlotCoeff (s:J↪I) (P:MvPolynomial I F):F:=coeff ((ones J).embDomain s) P
def SparsePole (v:Val (K:=F)) (lam:ℤ) (s:J↪I) (P:MvPolynomial I F):Prop:=
    ∀m:J→₀ℕ,occupied m→m≠ones J→At v (-lam) (coeff (m.embDomain s) P)
def targetCorner (h:J→ℕ) (T:F) (u:J→Bool):F:=eval (point h u) (monomial (ones J) T)

theorem sparse_recovery (v:Val (K:=F)) (normal:v 2=1) (s:J↪I) (b:I→J) (hb:∀j,b (s j)=j)
    (h:J→ℕ) (floor:ℕ) (small:∀j,floor≤h j) (p lam:ℤ) (P:MvPolynomial I F) (T:F)
    (pole:SparsePole v lam s P) (samples:∀u,Error v p (eval (sparse s b h u) P) (targetCorner h T u)):
    Error v (min (p-volume h) ((floor:ℤ)-lam)) (SlotCoeff s P) T:=by
  have a:=recover v normal h floor small p lam (pinProject s b P) T (fun m _ occ rep=>by
    rw [coeff_pinProject s b hb];exact pole m occ rep) (by intro u;rw [projection];exact samples u)
  rwa [coeff_pinProject s b hb] at a

theorem sparse_degree (v:Val (K:=F)) (normal:v 2=1) (s:J↪I) (b:I→J) (hb:∀j,b (s j)=j)
    (h:J→ℕ) (p:ℤ) (P:MvPolynomial I F) (T:F) (deg:∀m∈P.support,m.degree≤Fintype.card J)
    (samples:∀u,Error v p (eval (sparse s b h u) P) (targetCorner h T u)):
    Error v (p-volume h) (SlotCoeff s P) T:=by
  have a:=recover_degree v normal h p (pinProject s b P) T (by
    intro m hm;have ne_:coeff m (pinProject s b P)≠0:=mem_support_iff.mp hm
    rw [coeff_pinProject s b hb] at ne_;simpa only [embedded_degree] using deg _ (mem_support_iff.mpr ne_))
    (by intro u;rw [projection];exact samples u)
  rwa [coeff_pinProject s b hb] at a

theorem sparse_common (v:Val (K:=F)) (normal:v 2=1) (s:J↪I) (lam:ℤ) (P:MvPolynomial I F)
    (integral:∀m,At v 0 (coeff m (C ((2:F)^lam)*P))):SparsePole v lam s P:=by
  intro m _ _;have h:=integral (m.embDomain s);rw [coeff_C_mul,mul_comm] at h
  have a:=at_div v h (zpow_value v normal lam);rw [mul_div_cancel_right₀ _ (zpow_ne_zero _ (two_ne v normal)),Int.zero_sub] at a;exact a

theorem common_division (v:Val (K:=F)) (normal:v 2=1) (lam:ℤ) (extra:ℕ) (P:MvPolynomial I F)
    (integral:∀m,At v 0 (coeff m (C ((2:F)^lam)*P))):
    ∀m,At v 0 (coeff m (C ((2:F)^(lam+extra))* (C ((2:F)^extra)⁻¹*P))):=by
  intro m;rw [zpow_add₀ (two_ne v normal),zpow_natCast,←mul_assoc,←map_mul]
  rw [mul_inv_cancel_right₀ (pow_ne_zero _ (two_ne v normal))];exact integral m

end Paper7.GlobalSlot
#print axioms Paper7.GlobalSlot.sparse_recovery
#print axioms Paper7.GlobalSlot.common_division
