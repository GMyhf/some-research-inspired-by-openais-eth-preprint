import Paper7.CircuitReductionLinearScale
import Paper7.CircuitReductionPaddedVerifier

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open CircuitEncoding ReductionLanguages Filter WidthFiles

theorem weak_of_polynomial (G:PolynomialCircuits) (P:LinearPresentation L):Weak L:=by
  obtain ⟨V,checker⟩:=ExplicitFile.fixed_verifier false
  have gen:=padded_file P V
  obtain ⟨A,i,window⟩:=length_bound gen
  obtain ⟨R,a,H,j,produce⟩:=gen
  obtain ⟨D,K,d,f,small,solve⟩:=G (A+i)
  let m:=WidthPadding.size P.coefficient
  let price:=fun n=>H*(n+1)^j+1+K*(A*(n+1)^i+1)^d
  have poly:PolyBound price:=by
    unfold price;repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,u,bound⟩:=poly
  let time:=fun n=>(C+1)*(n+1)^u*2^(f (m n))
  refine ⟨call R a D,time,?_,?_⟩
  · intro x;let n:=x.1;let w:=needed P x;let y:=paddedFile P V x;let c:=instance_ V (listed P x) w;let g:=2^(f w)
    have lim:y.1≤w^(A+i):=(window x).trans (WidthPadding.large_file P.coefficient A i n)
    have finish:=solve w c lim
    obtain ⟨t,work,answer⟩:=through (produce x) finish (represented P V checker x)
    refine ⟨t,?_,answer⟩
    have cost:K*(y.1+1)^d≤K*(A*(n+1)^i+1)^d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (window x) 1) d)
    have first:H*(n+1)^j+1≤(H*(n+1)^j+1)*g:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have all_:=Nat.add_le_add first (Nat.mul_le_mul_right g cost)
    rw [←Nat.add_mul] at all_
    change t≤H*(n+1)^j+1+K*(y.1+1)^d*g at work
    have extra:price n≤(C+1)*(n+1)^u:=(bound n).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    exact work.trans (all_.trans (Nat.mul_le_mul_right g extra))
  · have sub:=WidthPadding.scaled P.coefficient f small
    apply ReductionCalls.polynomial_exponential sub (C+1) u (by have:=Nat.cast_nonneg (α:=ℝ) C;linarith) (Eventually.of_forall (fun n=>Nat.cast_nonneg _))
    apply Eventually.of_forall;intro n
    simp only [time,Function.comp_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_natCast]
    rfl

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.weak_of_polynomial

