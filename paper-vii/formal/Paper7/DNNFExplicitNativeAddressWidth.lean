import Paper7.DNNFExplicitNativeChartSizes
import Paper7.DNNFExplicitPinnedRawShape

/-! A compact geometry field uses the original source header width
plus a single fixed additive constant. The full physical wire count,
all component names and both halves of their charts fit. -/
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout PermissionUniversalLinearSize

def extra:ℕ:=131080
def addressBits (N:ℕ):=PinnedFile.digits N+extra

set_option exponentiation.threshold 131073 in
theorem field_fits (N:ℕ):4*S N<2^addressBits N:=by
  let B:=PinnedFile.digits N;let E:ℕ:=2^131072
  have cn:2*constant≤E:=by
    have eq:2*constant=2^34:=by decide
    exact eq.le.trans (Nat.pow_le_pow_right (by decide:0<2) (by decide:34≤131072))
  have bound₁:3*(2^131072+2*constant)≤6*E:=by omega
  have sizes:N*N+1≤2^B:=by
    have enough:N*N+PinnedFile.bound N+1≤2^B:=Nat.le_pow_clog (by decide) _
    omega
  have bound₂:24*(N*N)+2≤26*(2^B):=by omega
  have mass:4*S N≤3*(2^131072+2*constant)*(24*(N*N)+2):=(records N).trans_le ((physical_size N).symm.trans_le (linear N))
  have bound:=mass.trans (Nat.mul_le_mul bound₁ bound₂)
  have powers:2^addressBits N=(E*2^B)*256:=by
    change 2^(B+(131072+8))=_
    rw [pow_add,pow_add];change (2^B)*(E*256)=(E*2^B)*256;ring
  rw [powers];apply bound.trans_lt
  calc (6*E)*(26*2^B)=(E*2^B)*156:=by ring
       _ < (E*2^B)*256:=Nat.mul_lt_mul_of_pos_left (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))

theorem positive_S (N:ℕ):0<S N:=by
  unfold S W;apply Nat.mul_pos
  · exact Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos _)) (Nat.mul_pos (by decide) (NeZero.pos _))
  · exact NativeLayout.positive N

theorem slots_fit (N:ℕ):T N≤W N:=by
  rw [←slot_sixth];exact Nat.le_pow (by decide)
theorem words_fit (N:ℕ):W N≤S N:=by
  have Wp:0<W N:=by rw [←width_at];positivity
  have rp:=NativeLayout.positive N
  change W N≤W N*W N*NativeLayout.capacity N
  exact (Nat.le_mul_of_pos_right _ Wp).trans (Nat.le_mul_of_pos_right _ rp)
theorem groups_fit (N:ℕ):h N≤S N:=by
  have cap_:h N≤NativeLayout.capacity N:=by rw [cap_cubic];exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.two_pow_pos _))
  have wp:0<W N:=by rw [←width_at];positivity
  exact cap_.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos wp wp))

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.field_fits
