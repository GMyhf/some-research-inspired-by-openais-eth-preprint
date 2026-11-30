import Paper7.FinitePrecisionDiagonalPins

/-! The binomial filtration and independent left/right observation
losses on the actual width-two closed formulas. -/

namespace Paper7.DiagonalCNF
open AlgebraCapacity Filtered CanonicalLift DefinitionalCNF
open scoped BigOperators Matrix Classical
variable {m:ℕ}

def supportChart : (Fin m→Bool)≃Finset (Fin m) where
  toFun x:=Finset.univ.filter (fun i=>x i)
  invFun s i:=decide (i∈s)
  left_inv x:=by funext i;cases h:x i <;> simp [h]
  right_inv s:=by ext i;simp

theorem unit_weight (x:Fin m→Bool) : weight (fun _=>1) (fun _=>0) x=(supportChart x).card := by
  simp only [weight,supportChart,Equiv.coe_fn_mk,Nat.add_zero,Finset.sum_boole,Nat.cast_id]

def sizeClasses (t:ℕ) : {s:Finset (Fin m)//s.card<t} ≃
    ((k:Fin (min (m+1) t))×{s:Finset (Fin m)//s.card=k.val}) where
  toFun s:=⟨⟨s.val.card,lt_min (by have:=Finset.card_le_univ s.val;simpa using Nat.lt_succ_of_le this) s.2⟩,
    ⟨s.val,rfl⟩⟩
  invFun q:=⟨q.2.val,by rw [q.2.2];exact lt_of_lt_of_le q.1.isLt (min_le_right _ _)⟩
  left_inv _:=rfl
  right_inv q:=by
    obtain ⟨⟨k,hk⟩,⟨s,hs⟩⟩:=q
    change s.card=k at hs
    subst k
    rfl

theorem binomial_count (t:ℕ) :
    Nat.card {x:Fin m→Bool//weight (fun _=>1) (fun _=>0) x<t}=
      ∑k:Fin (min (m+1) t),m.choose k.val := by
  classical
  let h : {x:Fin m→Bool//weight (fun _=>1) (fun _=>0) x<t}≃{s:Finset (Fin m)//s.card<t}:=
    supportChart.subtypeEquiv (fun x=>by rw [unit_weight])
  rw [Nat.card_congr (h.trans (sizeClasses t)),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_finset_len,Fintype.card_fin]

theorem unit_width {n t:ℕ} {R K:Type*} [CommRing R] [Field K] (w:CoefficientWord R K t)
    (e:Fin n≃(Fin m→Bool)) : IsLeast {k|Factors (tested R (fun _=>1) (fun _=>0) e) k}
      (∑k:Fin (min (m+1) t),m.choose k.val) := by
  rw [←binomial_count]
  exact observed_width w _ _ e

theorem add_weight (a b:Fin m→ℕ) (x:Fin m→Bool) :
    weight a b x=weight a (fun _=>0) x+weight (fun _=>0) b x := by
  unfold weight;rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  cases x i <;> simp

theorem two_tests {n:ℕ} (R:Type*) [CommRing R] (a b:Fin m→ℕ) (e:Fin n≃(Fin m→Bool)) :
    tested R a b e=tested R a (fun _=>0) e * (1:Matrix (Fin n) (Fin n) R) * tested R (fun _=>0) b e := by
  rw [Matrix.mul_one,tested_diagonal,tested_diagonal,tested_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1;funext i;rw [add_weight,pow_add]

theorem identity_test {n:ℕ} (R:Type*) [CommRing R] (e:Fin n≃(Fin m→Bool)) :
    tested R (fun _=>0) (fun _=>0) e=1 := by simp [tested_diagonal,weight]

#print axioms unit_width
#print axioms two_tests
#print axioms identity_test
end Paper7.DiagonalCNF
