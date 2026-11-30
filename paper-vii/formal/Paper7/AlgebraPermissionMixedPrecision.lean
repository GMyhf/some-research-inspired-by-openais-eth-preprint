import Paper7.AlgebraPermissionMixedSource

/-! Precision recovery in the presence of public fractional coefficients.
The coefficient times the error quantum must land in twice the integral
ring. An independent bound on the combined error is sufficient as well. -/
namespace Paper7.PermissionMixedPrecision
open Finset
open scoped BigOperators
variable {R L H T X:Type} [CommRing R] [Field L] [Field H] [Fintype T]

/-- If α = 2^(b−a) times an integral coefficient, its precision p is
sufficient as soon as b+p≥a+1. No cancellation in the recovery row is used. -/
theorem exponent (φ:R→+*L) (two:(2:L)≠0) (α:L) (a b p:ℕ) (z:R)
    (normalized:α*(2:L)^a=(2:L)^b*φ z) (enough:a+1≤b+p):
    ∃v:R,φ (2*v)=α*φ ((2:R)^p):=by
  let d:=b+p-(a+1)
  have power:a+1+d=b+p:=by dsimp [d];omega
  refine ⟨(2:R)^d*z,?_⟩
  simp only [map_mul,map_ofNat,map_pow]
  apply mul_right_cancel₀ (pow_ne_zero a two)
  calc (2*(2^d*φ z))*2^a=(2:L)^(a+1+d)*φ z:=by rw [pow_add,pow_succ];ring
       _=(2:L)^(b+p)*φ z:=by rw [power]
       _=(α*2^a)*2^p:=by rw [normalized,pow_add];ring
       _=(α*2^p)*2^a:=by ring

theorem termwise (φ:R→+*L) (α:T→L) (p:T→ℕ) (new old:T→X→R)
    (quantum:∀i,∃v:R,φ (2*v)=α i*φ ((2:R)^(p i)))
    (word:∀i x,(2:R)^(p i)∣new i x-old i x) (x:X):
    ∃e:R,(∑i,α i*φ (new i x))-(∑i,α i*φ (old i x))=φ (2*e):=by
  choose coeff hc using quantum
  choose err he using fun i=>word i x
  refine ⟨∑i,coeff i*err i,?_⟩
  rw [←sum_sub_distrib,mul_sum,map_sum]
  apply sum_congr rfl;intro i _
  calc α i*φ (new i x)-α i*φ (old i x)=α i*φ (new i x-old i x):=by rw [map_sub,mul_sub]
       _=φ (2*coeff i)*φ (err i):=by rw [he,map_mul,hc i];ring
       _=φ (2*(coeff i*err i)):=by rw [map_mul,map_mul,map_mul];ring

theorem cancellation (φ:R→+*L) (ψ:R→+*H) (two:(2:H)=0) (out:X→R) (row:X→L)
    (error:∀x,∃e:R,row x-φ (out x)=φ (2*e)):
    ∃safe:X→R,(∀x,φ (safe x)=row x) ∧ ∀x,ψ (safe x)=ψ (out x):=by
  choose e he using error
  refine ⟨fun x=>out x+2*e x,fun x=>?_,fun x=>?_⟩
  · dsimp only;rw [map_add,←he];ring
  · simp only [map_add,map_mul,map_ofNat,two,zero_mul,add_zero]

/-- A reversible public scaling of a pole-bearing numerical record
transfers its reciprocal to the public coefficient. -/
theorem rescale (α t z:L) (nz:t≠0):(α/t)*(t*z)=α*z:=by field_simp

#print axioms exponent
#print axioms termwise
#print axioms cancellation
end Paper7.PermissionMixedPrecision
