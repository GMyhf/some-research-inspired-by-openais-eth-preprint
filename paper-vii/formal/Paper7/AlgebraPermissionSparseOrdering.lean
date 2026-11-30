import Paper7.FinitePrecisionPromisePID
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Common greedy nodes of a finite attained scalar set. The chosen value
of each Newton product divides all its sample values. Dividing an input
polynomial successively by monic linear factors forces each Newton term
individually to satisfy every divisibility law known on the attained set. -/
namespace Paper7.SparseOrdering
open Finset Polynomial
variable {R S:Type} [CommRing R] [IsDomain R] [Fintype S] [Nonempty S]
variable (allDiv:∀x y:R,x∣y ∨ y∣x) (z:S→R)

omit [IsDomain R] [Fintype S] [Nonempty S] in
include allDiv in
private theorem minimum (A:Finset S) (f:S→R) (hn:A.Nonempty):
    ∃b∈A,∀x∈A,f b∣f x:=by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hn
  | insert x A hx ih =>
    by_cases ha:A.Nonempty
    · obtain ⟨b,mem,law⟩:=ih ha
      rcases allDiv (f b) (f x) with h|h
      · exact ⟨b,mem_insert_of_mem mem,fun y hy=>by
          rcases mem_insert.mp hy with rfl|hy;exact h;exact law y hy⟩
      · exact ⟨x,mem_insert_self ..,fun y hy=>by
          rcases mem_insert.mp hy with rfl|hy;exact dvd_rfl;exact h.trans (law y hy)⟩
    · have e:A=∅:=not_nonempty_iff_eq_empty.mp ha
      subst A;exact ⟨x,mem_insert_self ..,by simp⟩

noncomputable def best (H:R[X]):S:=(minimum allDiv univ (fun i=>H.eval (z i)) univ_nonempty).choose

omit [IsDomain R] in
theorem best_dvd (H:R[X]) (i:S):H.eval (z (best allDiv z H))∣H.eval (z i):=
  (minimum allDiv univ (fun i=>H.eval (z i)) univ_nonempty).choose_spec.2 i (mem_univ i)

noncomputable def factor:ℕ→R[X]
  | 0=>1
  | n+1=>factor n*(X-C (z (best allDiv z (factor n))))

noncomputable def node (n:ℕ):R:=z (best allDiv z (factor allDiv z n))
noncomputable def rest (P:R[X]):ℕ→R[X]
  | 0=>P
  | n+1=>rest P n /ₘ (X-C (node allDiv z n))
noncomputable def coefficient (P:R[X]) (n:ℕ):R:=(rest allDiv z P n).eval (node allDiv z n)

omit [IsDomain R] in
theorem recurrence (P:R[X]) (n:ℕ):
    C (coefficient allDiv z P n)+(X-C (node allDiv z n))*rest allDiv z P (n+1)=rest allDiv z P n:=by
  unfold coefficient
  rw [←modByMonic_X_sub_C_eq_C_eval];exact modByMonic_add_div _ (monic_X_sub_C _)

omit [IsDomain R] in
theorem summation (P:R[X]) (n:ℕ):
    (∑i∈range n,factor allDiv z i*C (coefficient allDiv z P i))+factor allDiv z n*rest allDiv z P n=P:=by
  induction n with
  | zero => simp [factor,rest]
  | succ n ih =>
    apply Eq.trans _ ih
    rw [Finset.sum_range_succ,add_assoc]
    congr 1
    change _+factor allDiv z n*(X-C (node allDiv z n))*_=_
    rw [mul_assoc,←mul_add,recurrence]

theorem remainder_degree (P:R[X]) (n:ℕ):(rest allDiv z P n).natDegree=P.natDegree-n:=by
  induction n with
  | zero => simp [rest]
  | succ n ih => rw [rest,natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C,ih];omega

theorem no_remainder (P:R[X]) {n:ℕ} (enough:P.natDegree<n):rest allDiv z P n=0:=by
  cases n with
  | zero => omega
  | succ n =>
    have h:(rest allDiv z P n).natDegree=0:=by rw [remainder_degree];omega
    change _ /ₘ (X-C (node allDiv z n))=0
    apply (divByMonic_eq_zero_iff (monic_X_sub_C _)).mpr
    rw [degree_X_sub_C]
    by_cases q:rest allDiv z P n=0
    · rw [q,degree_zero];exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree q,h];decide

theorem exact (P:R[X]) {n:ℕ} (enough:P.natDegree<n):
    ∑i∈range n,factor allDiv z i*C (coefficient allDiv z P i)=P:=by
  simpa [no_remainder allDiv z P enough] using summation allDiv z P n

omit [IsDomain R] in
theorem laws (P:R[X]) (M:R) (law:∀i,M∣P.eval (z i)) (n:ℕ):
    (∀i,M∣(factor allDiv z n).eval (z i)*(rest allDiv z P n).eval (z i)) ∧
    (∀i,M∣(factor allDiv z n).eval (z i)*coefficient allDiv z P n):=by
  have transfer (n) (h:∀i,M∣(factor allDiv z n).eval (z i)*(rest allDiv z P n).eval (z i)):
      ∀i,M∣(factor allDiv z n).eval (z i)*coefficient allDiv z P n:=by
    intro i
    obtain ⟨t,ht⟩:=best_dvd allDiv z (factor allDiv z n) i
    have v:=h (best allDiv z (factor allDiv z n))
    exact v.trans ⟨t,by dsimp only [coefficient,node];rw [ht];ring⟩
  induction n with
  | zero =>
    have h:∀i,M∣(factor allDiv z 0).eval (z i)*(rest allDiv z P 0).eval (z i):=by simpa [factor,rest] using law
    exact ⟨h,transfer 0 h⟩
  | succ n ih =>
    have next (i:S):M∣(factor allDiv z (n+1)).eval (z i)*(rest allDiv z P (n+1)).eval (z i):=by
      have r:=congrArg (Polynomial.eval (z i)) (recurrence allDiv z P n)
      simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X] at r
      have step:=dvd_sub (ih.1 i) (ih.2 i)
      change M∣(factor allDiv z n*(X-C (node allDiv z n))).eval _*_
      rw [eval_mul,eval_sub,eval_C,eval_X]
      convert step using 1;rw [←r];ring
    exact ⟨next,transfer _ next⟩

theorem dyadic (a b:TruncatedProbeMenu.Base):a∣b ∨ b∣a:=by
  by_cases x:a=0
  · exact Or.inr (x ▸ dvd_zero _)
  by_cases y:b=0
  · exact Or.inl (y ▸ dvd_zero _)
  obtain ⟨j,hi⟩:=PromisePrecision.base_power_associated a x
  obtain ⟨k,hk⟩:=PromisePrecision.base_power_associated b y
  rcases le_total j k with le|le
  · exact Or.inl (hi.dvd_iff_dvd_left.mp (hk.dvd_iff_dvd_right.mp (pow_dvd_pow _ le)))
  · exact Or.inr (hk.dvd_iff_dvd_left.mp (hi.dvd_iff_dvd_right.mp (pow_dvd_pow _ le)))

theorem dvr [IsDiscreteValuationRing R] (a b:R):a∣b ∨ b∣a:=ValuationRing.dvd_total a b

#print axioms laws
#print axioms exact
#print axioms dyadic
#print axioms dvr
end Paper7.SparseOrdering
