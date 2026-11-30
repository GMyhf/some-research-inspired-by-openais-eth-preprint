import Paper7.CircuitOracleThinExamplesSubpower

namespace Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
open ReductionLanguages Counter

theorem exp_size {f : ℕ→ℕ} (h : PolyBound f):∃K,∀n,f n≤2^(K*height n):=by
  obtain ⟨c,d,bounds⟩:=h
  refine ⟨c+d,fun n=>?_⟩
  have base:n+1≤2^height n:=(Fields.width_pos (n+1)).le
  have coeff:c≤2^c:=Nat.lt_two_pow_self.le
  have step := (bounds n).trans (Nat.mul_le_mul coeff (Nat.pow_le_pow_left base d))
  rw [←pow_mul,←pow_add] at step
  apply step.trans (Nat.pow_le_pow_right (by decide) ?_)
  have one:=positive n;nlinarith [Nat.le_mul_of_pos_right c one]
theorem height_image {f : ℕ→ℕ} (h : PolyBound f):∃K,∀n,height (f n)≤K*height n:=by
  obtain ⟨K,b⟩:=exp_size (h.add (PolyBound.constant 2))
  exact ⟨K,fun n=>by rw [height_exact,Nat.clog_le_iff_le_pow (by decide : 1<2)];exact b n⟩
theorem square_image {f : ℕ→ℕ} (h : PolyBound f):∃K,∀n,square (f n)+1≤K*square n:=by
  obtain ⟨K,b⟩:=height_image h
  refine ⟨K^2+1,fun n=>?_⟩
  have level:=Nat.pow_le_pow_left (b n) 2
  have pos:=positive n
  unfold square;rw [Nat.mul_pow] at level
  nlinarith [sq_nonneg ((height n:ℤ)-1)]
theorem files {f : ℕ→ℕ} (h : PolyBound f):
    ∃K,∀x:Input,2^height x.1≤(GatePrinter.output f x).1 ∧ (GatePrinter.output f x).1≤2^(K*height x.1):=by
  obtain ⟨K,b⟩:=exp_size (Gates.Lower.polynomial_size h)
  refine ⟨K,fun x=>?_⟩;rw [Gates.Lower.file_size]
  have low:=Nat.pow_log_le_self 2 (by omega : x.1+1≠0)
  change 2^((x.1+1).log2+1)≤_ ∧ _
  rw [pow_succ,Nat.log2_eq_log_two]
  exact ⟨by unfold Gates.Lower.size;omega,b x.1⟩

theorem square_size : ∃K,∀x : Input,2^(Nat.sqrt (square x.1))≤(GatePrinter.output square x).1 ∧
    (GatePrinter.output square x).1≤2^(K*Nat.sqrt (square x.1)):=by
  obtain ⟨K,s⟩:=files (GatePrinter.thin_polynomial square_hypotheses)
  exact ⟨K,fun x=>by simpa only [square,Nat.sqrt_eq'] using s x⟩
theorem root_size : ∃K,∀x : Input,let w:=exponential x.1;let S:=(GatePrinter.output exponential x).1
    S≤2^(K*w.log2^2) ∧ 2^(K*w.log2^2)=w^(K*w.log2):=by
  obtain ⟨K,s⟩:=files (GatePrinter.thin_polynomial exponential_hypotheses)
  refine ⟨K,fun x=>?_⟩
  have two:(exponential x.1).log2=root x.1:=by simp [exponential,Nat.log2_eq_log_two,Nat.log_pow]
  have a:height x.1≤(root x.1)^2:=(Fields.minima 1 _).1
  dsimp only;rw [two]
  refine ⟨(s x).2.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left K a)),?_⟩
  rw [exponential,←pow_mul];congr 1;ring

end Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples.root_size

