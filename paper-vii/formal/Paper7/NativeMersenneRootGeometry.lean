import Paper7.NativeMersenneSupport
import Paper7.FinitePrecisionNativePackets
import Paper7.FinitePrecisionModeLabels

/-! Exact signed grid positions of the first root probe of a full
packet. The selected even row x=2i uses tile zero and the source column
in position two. All odd rows see the local value from that column. -/
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy NativePackets ModeLabels

def rootPoint (a:ℕ):Word (a+1):=((2^a+1:ℕ):Word (a+1))
def rowAnchor (a i:ℕ):Word (a+1):=((2^a-2*i:ℕ):Word (a+1))
def otherColumn (a i:ℕ):Word (a+1):=((2^a+2-(2*i+1):ℕ):Word (a+1))

theorem root_val (a:ℕ) (ha:0<a):(rootPoint a).val=2^a+1:=by
  have hp:1<2^a:=one_lt_pow₀ (by decide) ha.ne'
  rw [rootPoint,ZMod.val_natCast,Nat.mod_eq_of_lt];rw [pow_succ];omega

theorem actual_chart (a:ℕ) (ha:0<a):node (origin a) (rootPoint a)=1 ∧ Active 0 (rootPoint a):=by
  have e:node (origin a) (rootPoint a)=1:=by
    simp only [node,gap,root_val a ha,origin,ZMod.val_natCast]
    have hp:=Nat.two_pow_pos a;rw [Nat.mod_eq_of_lt (by rw [pow_succ];omega)];omega
  exact ⟨e,0,by rw [e];norm_num⟩

theorem even_row (a i:ℕ) (ha:0<a) (slot:2*i<2^a):
    gap (rootPoint a) (rowAnchor a i)=2*(i:ℤ)+1:=by
  simp only [gap,root_val a ha,rowAnchor,ZMod.val_natCast]
  have hp:=Nat.two_pow_pos a
  rw [Nat.mod_eq_of_lt (by rw [pow_succ];omega)];omega

theorem odd_row (a i:ℕ) (ha:0<a) (slot:2*i+1<2^a):
    gap (rootPoint a) (otherColumn a i)=2*(i:ℤ):=by
  simp only [gap,root_val a ha,otherColumn,ZMod.val_natCast]
  have hp:1<2^a:=one_lt_pow₀ (by decide) ha.ne'
  rw [Nat.mod_eq_of_lt (by rw [pow_succ];omega)];omega

theorem local_bit (a i:ℕ) (ha:0<a) (slot:2*i+1<2^a):
    rootPoint a=otherColumn a i ↔ i=0:=by
  have h:=odd_row a i ha slot
  constructor
  · intro eq;rw [eq] at h;unfold gap at h;omega
  · intro zero;apply ZMod.val_injective;unfold gap at h;omega

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.actual_chart
#print axioms Paper7.NativeMersenne.local_bit
