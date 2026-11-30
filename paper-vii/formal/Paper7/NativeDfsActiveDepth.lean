import Paper7.NativeDfsActiveThreshold
import Paper7.NativeDfsGraphPointRequest
/-! Derive the positivity required by every frozen active frame
from the original root size and successive actual eightfold edge
decreases. The root can choose the displayed fixed cutoff once. -/
namespace Paper7.NativeDfsActive.Depth

def threshold (C:ℕ):ℕ:=(131072*C+4)^2

theorem square_pow {l:ℕ} (large:4≤l):l*l≤2^l:=by
  induction l,large using Nat.le_induction with
  | base=>decide
  | succ l h ih=>rw [pow_succ];nlinarith

theorem original (s δ d E C:ℕ)
    (large:threshold C≤(s/δ).log2)
    (active:NativePrinted.leafThreshold s (s/δ).log2<E) (path:8^d*E≤C*s):
    let l:=(s/δ).log2;let u:=NativePrinted.levels l d;let a:=NativePrinted.exponent l d
    0<u ∧ u≤a ∧ u≤E ∧ 0<a ∧ (2^d)^3<C*l.sqrt:=by
  let l:=(s/δ).log2;let r:=l.sqrt
  have root:131072*C+4≤r:=Nat.le_sqrt.mpr (by simpa only [threshold,pow_two] using large)
  have rr:r*r≤l:=Nat.sqrt_le l
  have rpos:0<r:=by omega
  have lpos:4≤l:=by have:=Nat.sqrt_le_self l;change r≤l at this;omega
  have epos:0<E:=(Nat.zero_le _).trans_lt active
  have ce:=((Cut.ceil_test s r E rpos).mp active).2
  have s_lt:s<r*E:=by
    have nx:E-1<E:=Nat.sub_lt epos (by decide)
    exact ce.trans_lt ((Nat.mul_lt_mul_of_pos_right nx rpos).trans_eq (Nat.mul_comm E r))
  have cpos:0<C:=by
    by_contra zero;have c0:C=0:=Nat.eq_zero_of_not_pos zero
    have power:0<8^d*E:=Nat.mul_pos (Nat.pow_pos (by decide:0<8)) epos
    rw [c0,Nat.zero_mul] at path;omega
  have drop:8^d<C*r:=by
    apply Nat.lt_of_mul_lt_mul_right (a:=E)
    calc 8^d*E≤C*s:=path
         _<C*(r*E):=Nat.mul_lt_mul_of_pos_left s_lt cpos
         _=(C*r)*E:=(Nat.mul_assoc ..).symm
  have exp:2^d≤8^d:=Nat.pow_le_pow_left (by decide) _
  have init:131072*2^d≤l:=by
    calc 131072*2^d≤131072*(C*r):=Nat.mul_le_mul_left _ (exp.trans drop.le)
         _=(131072*C)*r:=(Nat.mul_assoc ..).symm
         _≤r*r:=Nat.mul_le_mul_right _ (by omega)
         _≤l:=rr
  have upos:0<NativePrinted.levels l d:=Nat.div_pos init (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have cover:=NativeDfsSchedule.Point.coordinate (l:=l) (j:=d)
  have lr:l*r≤s:=by
    have es:2^l≤s:=(Nat.log2_self_le (show s/δ≠0 by intro h;dsimp only [l] at lpos;rw [h] at lpos;contradiction)).trans (Nat.div_le_self ..)
    exact (Nat.mul_le_mul_left _ (Nat.sqrt_le_self l)).trans ((square_pow lpos).trans es)
  have e:l<E:=Nat.lt_of_mul_lt_mul_right (lr.trans_lt (s_lt.trans_eq (Nat.mul_comm r E)))
  refine ⟨upos,cover,(Nat.div_le_self ..).trans e.le,upos.trans_le cover,?_⟩
  rw [←pow_mul,Nat.mul_comm d 3,pow_mul];exact drop
end Paper7.NativeDfsActive.Depth
#print axioms Paper7.NativeDfsActive.Depth.original
