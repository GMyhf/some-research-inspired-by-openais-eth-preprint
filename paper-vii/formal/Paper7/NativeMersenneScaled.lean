import Paper7.NativeMersenneConcrete
import Paper7.AlgebraNativePrintedParameters

/-! A dyadic subsequence uses the exact printed root scale. The matching
has a whole number of full ordered-label templates. The largest allowed
Mersenne size and the actual Hermite precision satisfy explicit bounds. -/
namespace Paper7.NativeMersenne.Scale
open NativePrinted

def rootLog (s:ℕ):ℕ:=131072*(2^(s+4))^2
def sq (s:ℕ):ℕ:=2^(s+4)
def u (s:ℕ):ℕ:=(sq s)^2
def a (s:ℕ):ℕ:=2*u s
def j (s:ℕ):ℕ:=a s-6-(s+4)
def k (s:ℕ):ℕ:=2^(j s)-1
def side (s:ℕ):ℕ:=2^(a s)
def edges (s:ℕ):ℕ:=2^(rootLog s)
def classRepeats (s:ℕ):ℕ:=2^(rootLog s-13*a s)
def blocks (s:ℕ):ℕ:=2^(rootLog s-a s-6)
def chosen (s:ℕ):ℕ:=63*blocks s
def height (s:ℕ):ℕ:=(3*edges s+u s-1)/u s
def width (s p:ℕ):ℕ:=p+8*height s*side s+8*edges s*(a s+1)

theorem roots (s:ℕ):
    levels (rootLog s) 0=u s ∧ exponent (rootLog s) 0=a s ∧ (sq s)^2=u s:=by
  simp [levels,rootLog,exponent,u,sq,a]

theorem growth (s:ℕ):s+16≤sq s:=by
  induction s with
  | zero=>decide
  | succ s ih=>have e:sq (s+1)=2*sq s:=by unfold sq;rw [show s+1+4=(s+4)+1 by omega,pow_succ];omega
               omega

theorem scaled (s:ℕ):
    s+10+j s=a s ∧ a s+2≤k s ∧ side s=64*sq s*(k s+1) ∧ 2*k s≤side s:=by
  have gr:=growth s
  have top:s+32≤u s:=by
    have p:16≤sq s:=by omega
    unfold u;nlinarith [Nat.mul_le_mul_right (sq s) p]
  have defj:s+10+j s=a s:=by unfold j a;omega
  have js:s+32≤j s:=by unfold j a;omega
  have pow (x:ℕ):2*x+4≤2^(x+4):=by
    induction x with
    | zero=>decide
    | succ x ih=>rw [show x+1+4=(x+4)+1 by omega,pow_succ];omega
  have strong:2*(j s-4)+4≤2^(j s):=by simpa only [Nat.sub_add_cancel (show 4≤j s by omega)] using pow (j s-4)
  have min_:a s+2≤k s:=by unfold k;omega
  have eq_:side s=64*sq s*(k s+1):=by
    have p:=Nat.two_pow_pos (j s)
    rw [side,←defj,show s+10+j s=6+(s+4)+j s by omega,pow_add,pow_add,sq,k,Nat.sub_add_cancel (by omega)];rfl
  have room:2*k s≤side s:=by
    rw [eq_];have p:2≤64*sq s:=by omega
    nlinarith [Nat.mul_le_mul_right (k s+1) p]
  exact ⟨defj,min_,eq_,room⟩

theorem balanced_size (s:ℕ):
    edges s=side s*2^(12*a s)*classRepeats s ∧ edges s=64*blocks s*side s:=by
  have hu:0<u s:=by unfold u sq;positivity
  have rt:rootLog s=131072*u s:=rfl
  have le:13*a s≤rootLog s:=by rw [a,rt];omega
  have le':a s+6≤rootLog s:=by rw [a,rt];omega
  refine ⟨?_,?_⟩
  · rw [edges,side,classRepeats,←pow_add,←pow_add];congr 1;omega
  · change 2^rootLog s=(2^6:ℕ)*2^(rootLog s-a s-6)*2^(a s)
    rw [←pow_add,←pow_add];congr 1;omega

theorem height_bound (s:ℕ):3*edges s≤height s*u s:=by
  have pos:0<u s:=by unfold u sq;positivity
  have rem:=Nat.mod_lt (3*edges s+u s-1) pos
  have id:=Nat.div_add_mod (3*edges s+u s-1) (u s)
  unfold height;rw [Nat.mul_comm (_ / _)] ;omega

theorem fits (s p:ℕ):3*chosen s*k s^2<width s p:=by
  have pos:0<u s:=by unfold u sq;positivity
  have pp:0<blocks s:=Nat.two_pow_pos _
  have ss:0<sq s:=Nat.two_pow_pos _
  have eq_:side s=64*sq s*(k s+1):=(scaled s).2.2.1
  have ee:= (balanced_size s).2
  have ht:=Nat.mul_le_mul_right (8*side s) (height_bound s)
  have q:3*chosen s*k s^2*u s<3*edges s*(8*side s):=by
    rw [chosen,u,ee,eq_]
    nlinarith only [Nat.zero_lt_succ (k s),Nat.zero_lt_succ (k s^2),
      Nat.mul_pos pp (Nat.mul_pos ss ss),Nat.zero_le (blocks s*sq s^2*k s),Nat.zero_le (blocks s*sq s^2*k s^2)]
  have bw:(3*chosen s*k s^2)*u s<(8*height s*side s)*u s:=by nlinarith only [q,ht]
  have reduced:=Nat.lt_of_mul_lt_mul_right bw
  unfold width;omega

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.fits
