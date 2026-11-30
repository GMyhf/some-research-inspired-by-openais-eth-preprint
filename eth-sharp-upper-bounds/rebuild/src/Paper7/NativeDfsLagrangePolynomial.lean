import Paper7.FinitePrecisionNativeProbes

/-! An address-ordered rectangular recurrence builds the numerator
of an actual Lagrange basis polynomial at every requested degree.
Its denominator is accumulated over exactly the same indices. -/
noncomputable section
namespace Paper7.NativeDfsLagrange
open Polynomial Finset NativeProbes
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R]

def factor (x:ℕ→R) (i k:ℕ):R[X]:=if k=i then 1 else X-C (x k)
def numer (x:ℕ→R) (i k:ℕ):R[X]:=∏z∈range k,factor x i z
def denom (x:ℕ→R) (i k:ℕ):R:=∏z∈range k,if z=i then 1 else x i-x z

theorem start (x:ℕ→R) (i d:ℕ):(numer x i 0).coeff d=(if d=0 then 1 else 0) ∧ denom x i 0=1:=by
  simp [numer,denom,coeff_one]

theorem step_coeff (x:ℕ→R) (i k d:ℕ):
    (numer x i (k+1)).coeff d=if k=i then (numer x i k).coeff d else
      (if d=0 then 0 else (numer x i k).coeff (d-1))-(numer x i k).coeff d*x k:=by
  rw [numer,prod_range_succ];change (numer x i k*factor x i k).coeff d=_
  by_cases same:k=i
  · rw [factor,if_pos same,if_pos same,mul_one]
  · rw [factor,if_neg same,if_neg same,mul_sub,coeff_sub,coeff_mul_C]
    congr 1;cases d with
    | zero=>simp
    | succ j=>rw [coeff_mul_X];simp

theorem step_den (x:ℕ→R) (i k:ℕ):denom x i (k+1)=if k=i then denom x i k else denom x i k*(x i-x k):=by
  rw [denom,prod_range_succ];change denom x i k*(if k=i then 1 else _)=_
  split <;>simp_all

theorem omit_product {M:Type} [CommMonoid M] (i:Fin N) (g:ℕ→M):
    (∏z∈range N,if z=i.val then 1 else g z)=∏q∈univ.erase i,g q.val:=by
  classical
  rw [←Fin.prod_univ_eq_prod_range]
  let v:=fun q:Fin N=>if q.val=i.val then (1:M) else g q.val
  change ∏q,v q=_
  rw [←mul_prod_erase univ v (mem_univ i),show v i=1 from if_pos rfl,one_mul]
  apply prod_congr rfl;intro j hj
  exact if_neg (fun e=>(mem_erase.mp hj).1 (Fin.ext e))

theorem nodal (x:ℕ→R) (i:Fin N):
    numer x i.val N=∏j∈univ.erase i,(X-C (x j.val)) ∧ denom x i.val N=NativeProbes.den (fun j:Fin N=>x j.val) i:=
  ⟨omit_product i _,omit_product i _⟩

theorem terms (x y:ℕ→R) (i:Fin N) (d:ℕ):
    ((y i.val*Ring.inverse (denom x i.val N))*(numer x i.val N).coeff d)=
    (C (y i.val)*NativeProbes.basis (fun j:Fin N=>x j.val) i).coeff d:=by
  obtain ⟨num,den⟩:=nodal x i
  rw [num,den,NativeProbes.basis,←mul_assoc,←map_mul,coeff_C_mul]

theorem final_coeff (x y:ℕ→R) (N d:ℕ):
    (∑i∈range N,(y i*Ring.inverse (denom x i N))*(numer x i N).coeff d)=
      (NativeProbes.interpolate (fun i:Fin N=>x i.val) (fun i=>y i.val)).coeff d:=by
  rw [←Fin.sum_univ_eq_sum_range,NativeProbes.interpolate,finset_sum_coeff]
  exact sum_congr rfl (fun i _=>terms x y i d)
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.final_coeff
