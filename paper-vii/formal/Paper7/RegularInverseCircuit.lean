import Paper7.RegularPortSeries
import Paper7.HomogeneousCompilation
import Mathlib.Data.Fin.Tuple.Basic

/-! A shared quadratic-cost compiler for truncated regular reciprocals.
Only the inverse of the public constant coefficient is supplied as a scalar;
all positive coefficients are computed by actual convolution gates. -/

namespace Paper7.RegularInverseCircuit

open scoped BigOperators
open TreeDescent HomogeneousCompilation PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

theorem reciprocal_recurrence (φ : PowerSeries S) (u : Sˣ) (n : ℕ) (hn : n≠0) :
    coeff n (invOfUnit φ u)=-(↑u⁻¹:S)*
      ∑ k : Fin n, coeff (n-k.val) φ*coeff k.val (invOfUnit φ u) := by
  rw [coeff_invOfUnit,if_neg hn]
  congr 1
  rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [Finset.sum_range_succ]
  simp only [lt_self_iff_false,if_false,add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k => coeff (n-k) φ*coeff k (invOfUnit φ u)) n]
  apply Finset.sum_congr rfl
  intro k hk
  rw [if_pos (Finset.mem_range.mp hk)]

abbrev State (d n : ℕ) := Fin (d+1) ⊕ Fin n

def nextExpr (d : ℕ) (a : R) (n : ℕ) (hn : n≤d) : Expr R (State d n) :=
  if n=0 then .atom (.inr a)
  else .binary .mul (.atom (.inr (-a)))
    (sumExpr n fun k => .binary .mul (.atom (.inl (.inl ⟨n-k.val,by omega⟩)))
      (.atom (.inl (.inr k))))

theorem next_cost (d : ℕ) (a : R) (n : ℕ) (hn : n≤d) :
    (nextExpr d a n hn).ops≤2*n+1 := by
  unfold nextExpr
  split_ifs <;> simp [Expr.ops,sumExpr_ops,two_mul]

def append (d : ℕ) (a : R) (n : ℕ) (hn : n≤d) :
    Circuit R (State d n) (State d (n+1)) :=
  .seq (.par (.wiring fun z => .inl z) (nextExpr d a n hn).compile)
    (.wiring fun z => match z with
      | .inl j => .inl (.inl (.inl j))
      | .inr k => Fin.snoc (α:=fun _ : Fin (n+1) => Wire R (State d n ⊕ Unit))
          (fun i => (Sum.inl (Sum.inl (Sum.inr i)) : Wire R (State d n ⊕ Unit)))
          (Sum.inl (Sum.inr ())) k)

def buildPrefix (d : ℕ) (a : R) : (n : ℕ) → n≤d+1 → Circuit R (Fin (d+1)) (State d n)
  | 0, _ => .wiring fun z => match z with
      | .inl i => .inl i
      | .inr i => i.elim0
  | n+1, hn => .seq (buildPrefix d a n (by omega)) (append d a n (by omega))

theorem prefix_cost (d : ℕ) (a : R) (n : ℕ) (hn : n≤d+1) :
    (buildPrefix d a n hn).gates≤n^2 := by
  induction n with
  | zero => simp [buildPrefix,Circuit.gates]
  | succ n ih =>
      simp only [buildPrefix,append,Circuit.gates,Expr.compile_ops,zero_add,add_zero]
      have hp := ih (by omega)
      have he := next_cost d a n (by omega)
      nlinarith

noncomputable def values (φ : PowerSeries S) (u : Sˣ) (d n : ℕ) : State d n → S :=
  Sum.elim (fun k => coeff k.val φ) (fun k => coeff k.val (invOfUnit φ u))

theorem next_correct (f : R →+* S) (d : ℕ) (a : R) (n : ℕ) (hn : n≤d)
    (φ : PowerSeries S) (u : Sˣ) (ha : f a=(↑u⁻¹:S)) :
    (nextExpr d a n hn).evalMap f (values φ u d n)=coeff n (invOfUnit φ u) := by
  by_cases hz : n=0
  · subst n
    simp [nextExpr,Expr.evalMap,Wire.evalMap,ha]
  · simp only [nextExpr,if_neg hz,Expr.evalMap,Wire.evalMap,Sum.elim_inr,Op.eval,
      map_neg,ha,sumExpr_evalMap,Sum.elim_inl,values]
    exact (reciprocal_recurrence φ u n hz).symm

theorem append_correct (f : R →+* S) (d : ℕ) (a : R) (n : ℕ) (hn : n≤d)
    (φ : PowerSeries S) (u : Sˣ) (ha : f a=(↑u⁻¹:S)) :
    (append d a n hn).evalMap f (values φ u d n)=values φ u d (n+1) := by
  funext z
  cases z with
  | inl j => rfl
  | inr k =>
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa only [append,Circuit.evalMap,Wire.evalMap,Fin.snoc_last,Sum.elim_inl,
          Sum.elim_inr,Fin.val_last,values,expr_compile] using
          next_correct f d a n hn φ u ha
      · simp [append,Circuit.evalMap,Wire.evalMap,Fin.snoc_castSucc,values]

theorem prefix_correct (f : R →+* S) (d : ℕ) (a : R) (n : ℕ) (hn : n≤d+1)
    (φ : PowerSeries S) (u : Sˣ) (ha : f a=(↑u⁻¹:S)) :
    (buildPrefix d a n hn).evalMap f (fun k => coeff k.val φ)=values φ u d n := by
  induction n with
  | zero =>
      funext z
      cases z with
      | inl k => rfl
      | inr k => exact k.elim0
  | succ n ih =>
      simp only [buildPrefix,Circuit.evalMap]
      rw [ih]
      exact append_correct f d a n (by omega) φ u ha

def inverse (d : ℕ) (a : R) : Circuit R (Fin (d+1)) (Fin (d+1)) :=
  .seq (buildPrefix d a (d+1) le_rfl) (.wiring fun i => .inl (.inr i))

theorem inverse_cost (d : ℕ) (a : R) : (inverse d a).gates≤(d+1)^2 := by
  simpa only [inverse,Circuit.gates,add_zero] using prefix_cost d a (d+1) le_rfl

theorem inverse_correct (f : R →+* S) (d : ℕ) (a : R)
    (φ : PowerSeries S) (u : Sˣ) (ha : f a=(↑u⁻¹:S)) (k : Fin (d+1)) :
    (inverse d a).evalMap f (fun j => coeff j.val φ) k=coeff k.val (invOfUnit φ u) := by
  simp only [inverse,Circuit.evalMap,Wire.evalMap,Sum.elim_inl]
  rw [prefix_correct f d a (d+1) le_rfl φ u ha]
  rfl

#print axioms reciprocal_recurrence
#print axioms prefix_cost
#print axioms prefix_correct
#print axioms inverse_cost
#print axioms inverse_correct

end Paper7.RegularInverseCircuit
