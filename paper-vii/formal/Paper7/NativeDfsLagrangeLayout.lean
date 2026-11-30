import Paper7.NativeDfsLagrangePolynomial
import Paper7.NativeDfsRingExpression

/-! Ring registers are in source order, followed by consecutive pages
for each Lagrange point. A page contains its denominator followed by
the requested Taylor coefficients. The last page of each point holds
its scaled ordinate and all cumulative output coefficients. -/
noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeDfsRing WordSimulation.MultiTape CounterCode.Stmt.Emitter Polynomial Finset
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R]

def base (N:ℕ):ℕ:=2+N+N
def addr (N d i k c:ℕ):ℕ:=base N+(d+1)*((N+2)*i+k)+c
def entry (e w ell N:ℕ) (x y:ℕ→R) (i k c:ℕ):R:=
  if k=N+1 then if c=0 then y i*inverseWord e w ell (denom x i N)
    else ∑s∈range (i+1),(y s*inverseWord e w ell (denom x s N))*(numer x s N).coeff (c-1)
  else if c=0 then denom x i k else (numer x i k).coeff (c-1)

def model (e w ell N d:ℕ) (x y:ℕ→R) (q:ℕ):R:=
  if q=0 then 0 else if q=1 then 1 else if q<2+N then x (q-2) else if q<base N then y (q-(2+N))
  else let t:=q-base N;let r:=t/(d+1);entry e w ell N x y (r/(N+2)) (r%(N+2)) (t%(d+1))

theorem zero_model (e w ell N d:ℕ) (x y:ℕ→R):model e w ell N d x y 0=0:=rfl
theorem one_model (e w ell N d:ℕ) (x y:ℕ→R):model e w ell N d x y 1=1:=by simp [model]
theorem x_model (e w ell N d:ℕ) (x y:ℕ→R) (i:ℕ) (hi:i<N):model e w ell N d x y (2+i)=x i:=by
  simp only [model,if_neg (by omega:2+i≠0),if_neg (by omega:2+i≠1),if_pos (by omega:2+i<2+N),Nat.add_sub_cancel_left]
theorem y_model (e w ell N d:ℕ) (x y:ℕ→R) (i:ℕ) (hi:i<N):model e w ell N d x y (2+N+i)=y i:=by
  have lt:2+N+i<base N:=by unfold base;omega
  simp only [model,if_neg (by omega:2+N+i≠0),if_neg (by omega:2+N+i≠1),if_neg (by omega:¬2+N+i<2+N),
    if_pos lt,Nat.add_sub_cancel_left]

theorem cell (e w ell N d:ℕ) (x y:ℕ→R) (i k c:ℕ) (hk:k<N+2) (hc:c<d+1):
    model e w ell N d x y (addr N d i k c)=entry e w ell N x y i k c:=by
  let b:=base N;let r:=(N+2)*i+k;let q:=addr N d i k c
  have above:b≤q:=by change b≤b+(d+1)*r+c;omega
  have ge:2+N≤b:=Nat.le_add_right ..
  have dif:q-base N=(d+1)*r+c:=by change b+(d+1)*r+c-b=_;omega
  have a_:=PermissionCoordinateInput.digits r c (d+1) hc
  have b_:=PermissionCoordinateInput.digits i k (N+2) hk
  rw [Nat.mul_comm r _] at a_;rw [Nat.mul_comm i _] at b_
  change r/(N+2)=i ∧ r%(N+2)=k at b_
  change model e w ell N d x y q=_
  simp only [model,if_neg (by omega:q≠0),if_neg (by omega:q≠1),if_neg (by omega:¬q<2+N),
    if_neg (by omega:¬q<base N),dif,a_.1,a_.2,b_.1,b_.2]

def startT (N:Term k):Term k:=((Term.constant 2).plus N).plus N
def atT (N d i k c:Term h):Term h:=
  ((startT N).plus ((offset d 1).times (((offset N 2).times i).plus k))).plus c

theorem location (N d i k c:Term h) (v:Fin h→ℕ):(atT N d i k c).eval v=addr (N.eval v) (d.eval v) (i.eval v) (k.eval v) (c.eval v):=by
  simp only [atT,startT,offset,addr,base,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem earlier {N d i k c u v:ℕ} (hv:v<d+1) (less:u<k):
    addr N d i u v<addr N d i k c:=by
  have le_: (N+2)*i+u+1≤(N+2)*i+k:=by omega
  have mul:=Nat.mul_le_mul_left (d+1) le_
  rw [Nat.mul_succ] at mul
  unfold addr;omega

theorem prior_point {N d i k c j s v:ℕ} (small:s<N+2) (hv:v<d+1) (before_ : j < i):
    addr N d j s v<addr N d i k c:=by
  have step: (N+2)*(j+1)≤(N+2)*i:=Nat.mul_le_mul_left _ before_
  rw [Nat.mul_succ] at step
  have lo:(N+2)*j+s+1≤(N+2)*i+k:=by omega
  have mul:=Nat.mul_le_mul_left (d+1) lo;rw [Nat.mul_succ] at mul
  unfold addr;omega
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.cell
