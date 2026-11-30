import Paper7.AlgebraPermissionSparseGuardedDepth

/-! Explicit logarithmic consequence for polynomial phase budgets and a
logarithmic observation width. It holds for every finite input index. -/
namespace Paper7.SparseDepthGrowth
open SparseSchedule

theorem total (L:List ℕ) (A:ℕ) (caps:∀a∈L,a≤A):L.sum≤L.length*A:=by
  induction L with
  | nil=>simp
  | cons a L ih=>
    simpa only [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm a,Nat.add_comm A] using
      Nat.add_le_add (caps a (by simp)) (ih (fun i hi=>caps i (by simp [hi])))

theorem polynomial (N m c A C e:ℕ) (L:List ℕ) (caps:∀a∈L,a≤A)
    (aPoly:A≤(N+2)^e) (dPoly:L.length≤(N+2)^e) (observes:c≤C*Nat.clog 2 (N+2))
    (price:2^m≤2*2^(c*(L.length+1))*bound 2 (max 1 c+L.sum) L):
    m≤(2*C+3*e+5)*(L.length+1)*Nat.clog 2 (N+2):=by
  let n:=N+2
  let u:=Nat.clog 2 n
  have n2:2≤n:=by dsimp [n];omega
  have u1:1≤u:=by change 0<Nat.clog 2 n;exact Nat.clog_pos (by decide) (by omega)
  have un:u≤n:=(Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have scale:n≤2^u:=Nat.le_pow_clog (by decide) _
  have coef:C≤n^C:=by
    exact (Nat.le_of_lt (Nat.lt_two_pow_self (n:=C))).trans (Nat.pow_le_pow_left n2 C)
  have cp:max 1 c≤n^(C+1):=by
    apply max_le
    · exact Nat.one_le_pow _ _ (by omega)
    · exact observes.trans ((Nat.mul_le_mul coef un).trans_eq (pow_succ n C).symm)
  have lp:L.sum≤n^(e+e):=(total L A caps).trans ((Nat.mul_le_mul dPoly aPoly).trans_eq (pow_add n e e).symm)
  let B:=C+1+e+e
  have cum:max 1 c+L.sum≤n^(B+1):=by
    have low:=Nat.pow_le_pow_right (show 0<n by omega) (show C+1≤B by dsimp [B];omega)
    have high:=Nat.pow_le_pow_right (show 0<n by omega) (show e+e≤B by dsimp [B];omega)
    have both:=Nat.add_le_add (cp.trans low) (lp.trans high)
    exact both.trans ((show n^B+n^B=n^B*2 by omega) ▸ (show n^B*2≤n^(B+1) by rw [pow_succ];exact Nat.mul_le_mul_left _ n2))
  let E:=e+(B+1)
  have prod:A*(max 1 c+L.sum)≤n^E:=(Nat.mul_le_mul aPoly cum).trans_eq (pow_add n e (B+1)).symm
  have pos:0<n^E:=pow_pos (by omega) _
  have scale2:n^E≤2^(u*E):=(Nat.pow_le_pow_left scale _).trans_eq (pow_mul 2 u E).symm
  have fac:1+2*A*(max 1 c+L.sum)≤2^((E+2)*u):=by
    calc 1+2*A*(max 1 c+L.sum)≤4*n^E:=by rw [mul_assoc 2 A];omega
         _≤2^2*2^(u*E):=Nat.mul_le_mul_left _ scale2
         _=2^(2+u*E):=(pow_add 2 2 (u*E)).symm
         _≤_:=Nat.pow_le_pow_right (by decide) (by nlinarith)
  have logfac:= (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr fac
  have bound_:=SparsePhysicalDepth.logarithm c m L A caps price
  have first:=Nat.mul_le_mul_right (L.length+1) observes
  have last:=Nat.mul_le_mul_left L.length logfac
  change c≤C*u at observes
  change c*(L.length+1)≤C*u*(L.length+1) at first
  change L.length*Nat.clog 2 (1+2*A*(max 1 c+L.sum))≤L.length*((E+2)*u) at last
  dsimp [E,B] at last
  change m≤(2*C+3*e+5)*(L.length+1)*u
  nlinarith [Nat.zero_le (C*u),Nat.zero_le (e*u)]

#print axioms polynomial
end Paper7.SparseDepthGrowth
