import Paper7.GlobalSlotSharp

/-! An actual slot polynomial is a finite sum over assignments, with one
independent scalar from its own slot in each monomial. Its values on the
sparse grid agree with the target-corner function used in recovery. -/
noncomputable section
namespace Paper7.GlobalSlot
open MvPolynomial Finset NumericalPrecision GlobalTaylor.Dyadic
open scoped Classical BigOperators
variable {J I F A:Type} [Fintype J] [Field F]

def target (keys:Finset A) (select:A→J↪I) (value:A→F):MvPolynomial I F:=
    ∑a∈keys,monomial ((ones J).embDomain (select a)) (value a)

theorem term_eval (x:I→F) (r:J↪I) (c:F):eval x (monomial ((ones J).embDomain r) c)=c*∏j,x (r j):=by
  have su:(ones J).support=univ:=by ext j;simp
  rw [eval_monomial,Finsupp.prod,Finsupp.support_embDomain,prod_map];simp [su]

theorem target_value (h:J→ℕ) (T:F) (u:J→Bool):targetCorner h T u=T*∏j,point h u j:=by
  rw [targetCorner,eval_monomial,Finsupp.prod_fintype _ _ (by intro j;exact pow_zero _)];simp

theorem mismatch (b:I→J) (s r:J↪I) (hs:∀j,b (s j)=j) (hr:∀j,b (r j)=j) {j:J} (diff:r j≠s j):
    r j∉Set.range s ∧ (ones J).embDomain r≠(ones J).embDomain s:=by
  have out:r j∉Set.range s:=by rintro ⟨k,eq_⟩;have same:=congrArg b eq_;rw [hs,hr] at same;exact diff (same ▸ eq_.symm)
  refine ⟨out,?_⟩;intro e;have eq_:=DFunLike.congr_fun e (r j)
  rw [Finsupp.embDomain_apply,Finsupp.embDomain_notin_range _ _ _ out,ones_val] at eq_;omega

theorem target_sparse (keys:Finset A) (select:A→J↪I) (value:A→F) (s:J↪I) (b:I→J)
    (hs:∀j,b (s j)=j) (hr:∀a∈keys,∀j,b (select a j)=j) (h:J→ℕ) (u:J→Bool):
    eval (sparse s b h u) (target keys select value)=targetCorner h (SlotCoeff s (target keys select value)) u:=by
  rw [target_value,SlotCoeff,target,map_sum,coeff_sum,sum_mul];apply sum_congr rfl;intro a ha
  rw [term_eval,coeff_monomial];by_cases eq_:select a=s
  · rw [eq_,if_pos rfl];congr 1;apply prod_congr rfl;intro j _;simp [sparse,hs]
  · have dif:∃j,select a j≠s j:=by by_contra! same;apply eq_;ext j;exact same j
    obtain ⟨j,diff⟩:=dif
    have out:=mismatch b s (select a) hs (hr a ha) diff
    rw [if_neg out.2,zero_mul,prod_eq_zero (mem_univ j) (by simp [sparse,hr a ha j,Ne.symm diff]),mul_zero]

theorem original (v:Val (K:=F)) (normal:v 2=1) (keys:Finset A) (select:A→J↪I) (value:A→F)
    (s:J↪I) (b:I→J) (hs:∀j,b (s j)=j) (hr:∀a∈keys,∀j,b (select a j)=j)
    (h:J→ℕ) (floor:ℕ) (small:∀j,floor≤h j) (p lam:ℤ) (P:MvPolynomial I F)
    (pole:SparsePole v lam s P) (samples:∀u,Error v p (eval (sparse s b h u) P) (eval (sparse s b h u) (target keys select value))):
    Error v (min (p-volume h) ((floor:ℤ)-lam)) (SlotCoeff s P) (SlotCoeff s (target keys select value)):=by
  apply sparse_recovery v normal s b hs h floor small p lam P _ pole
  intro u;rw [←target_sparse _ _ _ _ b hs hr];exact samples u

end Paper7.GlobalSlot
#print axioms Paper7.GlobalSlot.original
#print axioms Paper7.GlobalSlot.target_sparse
