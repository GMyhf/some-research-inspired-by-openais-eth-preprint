import Paper7.NativeMersenneCompleteBudget
import Paper7.NativeDfsGeneralPoint

/-! Finite root bounds with the original rounded height and precision,
without a square or divisibility assumption on the logarithmic scale. -/
noncomputable section
namespace Paper7.NativeMersenne.Budget
open scoped BigOperators

def radius (u:ℕ):ℕ:=u.sqrt+1
def side (u:ℕ):ℕ:=2^(2*u)
def slice (u:ℕ):ℕ:=side u/(8*radius u)
def width (M u p:ℕ):ℕ:=p+8*NativeMesh.height M u*side u+8*M*(2*u+1)

theorem square (u:ℕ) (large:4≤u):
    u≤(radius u)^2 ∧ (radius u)^2≤4*u ∧ 8*radius u≤side u ∧ u*(2*u+1)≤side u:=by
  have sq:=Nat.sqrt_le' u;have up:=Nat.lt_succ_sqrt' u
  have pos:1≤u.sqrt:=Nat.sqrt_pos.mpr (by omega)
  have U:u.sqrt≤u:=Nat.sqrt_le_self _
  have cap:(2*u)^2≤side u:=Scale.square_power _ (by omega)
  have z:8*(u+1)≤(2*u)^2:=by nlinarith only [Nat.mul_le_mul_right u large,large]
  refine ⟨up.le,?_,(Nat.mul_le_mul_left 8 (Nat.add_le_add_right U 1)).trans (z.trans cap),?_⟩
  · unfold radius;nlinarith only [sq,Nat.mul_le_mul_right u.sqrt pos,pos]
  · exact (show u*(2*u+1)≤(2*u)^2 by nlinarith only [Nat.mul_le_mul_right u large]).trans cap

theorem slice_bounds (u:ℕ) (large:4≤u):
    0<slice u ∧ 8*radius u*slice u≤side u ∧ side u≤16*radius u*slice u:=by
  let U:=radius u;let D:=8*U;let k:=slice u
  have pos:0<D:=by dsimp [D,U,radius];omega
  have fits:D≤side u:=(square u large).2.2.1
  have kp:0<k:=Nat.div_pos fits pos
  have low:D*k≤side u:=Nat.mul_div_le _ _
  have hi:side u<D*(k+1):=by
    have r:=Nat.mod_lt (side u) pos
    have t:=Nat.div_add_mod (side u) D
    change D*k+side u%D=side u at t;nlinarith only [t,r]
  refine ⟨kp,low,?_⟩
  change side u≤16*U*k
  have double:D*(k+1)≤D*(2*k):=Nat.mul_le_mul_left _ (by omega)
  exact hi.le.trans (double.trans_eq (by dsimp only [D];ring))

theorem precision (M u p c:ℕ) (large:4≤u) (us:u≤M) (start:p≤c*M):
    24*M*side u≤width M u p*u ∧ width M u p*u≤(c+40)*M*side u:=by
  let H:=NativeMesh.height M u;let K:=side u
  have uv:0<u:=by omega
  have lo:3*M≤H*u:=by
    have r:=Nat.mod_lt (3*M+u-1) uv;have t:=Nat.div_add_mod' (3*M+u-1) u
    change _≤(3*M+u-1)/u*u;omega
  have hi:H*u≤4*M:=by
    have t:=Nat.div_mul_le_self (3*M+u-1) u;change (3*M+u-1)/u*u≤_;omega
  have a:u*(2*u+1)≤K:=(square u large).2.2.2
  have uK:u≤K:=(Nat.le_mul_of_pos_right u (Nat.zero_lt_succ _)).trans a
  have pK:=Nat.mul_le_mul start uK
  have hk:=Nat.mul_le_mul_right (8*K) hi
  have ok:=Nat.mul_le_mul_right (8*K) lo
  have ak:=Nat.mul_le_mul_left (8*M) a
  change 24*M*K≤(p+8*H*K+8*M*(2*u+1))*u ∧ _≤(c+40)*M*K
  constructor
  · nlinarith only [ok,Nat.zero_le (p*u),Nat.zero_le (8*M*(2*u+1)*u)]
  · change (p+8*H*K+8*M*(2*u+1))*u≤_;nlinarith only [pK,hk,ak]

theorem affordable (M B Q u p c:ℕ) (large:4≤u) (pos:0<M) (lower:M≤B*side u)
    (upper:B*side u≤3*M) (cross:B≤2*Q) (start:p≤c*M):
    let k:=slice u;let w:=width M u p
    0<k ∧ k≤M ∧ B*k≤M ∧ B*(k*(2*k))≤w-1 ∧ 2*k≤w-1 ∧ M≤32*radius u*(Q*k) ∧
      24*M*side u≤w*u ∧ w*u≤(c+40)*M*side u:=by
  let K:=side u;let U:=radius u;let k:=slice u;let w:=width M u p
  have b:0<B:=by
    by_contra! no
    have zero:B=0:=by omega
    have contradiction:=lower
    rw [zero,Nat.zero_mul] at contradiction
    omega
  have kp:0<k:=(slice_bounds u large).1
  have U1:0<U:=Nat.zero_lt_succ _
  have up:0<u:=by omega
  have sk:8*U*k≤K:=(slice_bounds u large).2.1
  have ks:K≤16*U*k:=(slice_bounds u large).2.2
  have L:K≤B*K:=Nat.le_mul_of_pos_left _ b
  have uK:3*u≤K:=by
    have z:u*(2*u+1)≤K:=(square u large).2.2.2
    exact (show 3*u≤u*(2*u+1) by nlinarith only [Nat.mul_le_mul_right u large]).trans z
  have us:u≤M:=by change B*K≤3*M at upper;omega
  obtain ⟨lo,hi⟩:=precision M u p c large us start
  change 24*M*K≤w*u at lo
  have Bsmall:3*k≤K:=by
    have:=Nat.mul_le_mul_right k (show 3≤8*U by omega);omega
  have rows:B*k≤M:=by
    have y:=Nat.mul_le_mul_left B Bsmall;nlinarith only [y,upper]
  have count:k≤B*k:=Nat.le_mul_of_pos_left _ b
  have ksq:6*k^2*u≤K^2:=by
    have z:=Nat.pow_le_pow_left sk 2
    have s:u≤U^2:=(square u large).1
    have t:=Nat.mul_le_mul_left (6*k^2) s
    nlinarith only [z,t,Nat.zero_le ((U*k)^2)]
  have weight_:2*B*k^2*u≤M*K:=by
    have s:=Nat.mul_le_mul_left B ksq
    have h:=Nat.mul_le_mul_right K upper
    nlinarith only [s,h]
  have mK:0<M*K:=Nat.mul_pos pos (Nat.two_pow_pos _)
  have fee:B*(k*(2*k))<w:=by
    apply Nat.lt_of_mul_lt_mul_right (a:=u);nlinarith only [weight_,lo,mK]
  have t:2*k≤B*(k*(2*k)):=by
    have t:=Nat.le_mul_of_pos_left (2*k) kp
    exact t.trans (Nat.le_mul_of_pos_left _ b)
  have lots:=lower.trans (Nat.mul_le_mul cross ks)
  have final_:M≤32*U*(Q*k):=lots.trans_eq (by ring)
  have weightCap:B*(k*(2*k))≤w-1:=by omega
  have modeCap:2*k≤w-1:=t.trans weightCap
  exact ⟨kp,count.trans rows,rows,weightCap,modeCap,final_,lo,hi⟩

end Paper7.NativeMersenne.Budget
#print axioms Paper7.NativeMersenne.Budget.precision
#print axioms Paper7.NativeMersenne.Budget.affordable
