import Paper7.NativePhysicalActiveGrid
import Paper7.NativeGraphPacketConstruction

/-! All three packing requirements at an actual active D1 node, using
the exact ceiling of twice the thousandth root of the original degree
ratio. The degree envelope is common to every recursive child. -/
set_option exponentiation.threshold 1010
namespace Paper7.NativePhysicalSlots.Packing
open NativePrinted

theorem envelope_exists (R:ℕ):∃n:ℕ,2^1000*R≤n^1000:=
  ⟨_,Nat.le_self_pow (by decide:1000≠0) (2^1000*R)⟩

def roundDegree (R:ℕ):ℕ:=Nat.find (envelope_exists R)
theorem rounded (R:ℕ):2^1000*R≤(roundDegree R)^1000:=Nat.find_spec (envelope_exists R)
theorem rounded_lower (R n:ℕ) (h:n<roundDegree R):n^1000<2^1000*R:=
  Nat.lt_of_not_ge (Nat.find_min (envelope_exists R) h)

theorem round_le (R:ℕ):roundDegree R≤2^(R.log2/1000+2):=by
  apply Nat.find_min'
  have upper:R<2^(R.log2+1):=by rw [Nat.log2_eq_log_two];exact Nat.lt_pow_succ_log_self (by decide) _
  calc 2^1000*R≤2^1000*2^(R.log2+1):=Nat.mul_le_mul_left _ upper.le
       _≤(2^(R.log2/1000+2))^1000:=by
         rw [←pow_add,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem root_log (n:ℕ) (enough:6≤n):n.sqrt≤2^(n/2):=by
  have high (j:ℕ):2*(j+3)+1≤2^(j+3):=by
    induction j with
    | zero=>decide
    | succ j ih=>rw [show j+1+3=j+3+1 by omega,pow_succ];omega
  have h:=high (n/2-3);rw [Nat.sub_add_cancel (by omega)] at h
  exact (Nat.sqrt_le_self n).trans (by omega)

theorem quotient_exists (s δ:ℕ) (p:0<δ):∃n:ℕ,2^1000*s≤n^1000*δ:=
  ⟨roundDegree s,(rounded s).trans (Nat.le_mul_of_pos_right _ p)⟩

def ratioRound (s δ:ℕ):ℕ:=if h:0<δ then Nat.find (quotient_exists s δ h) else 0
theorem rounded_ratio (s δ n:ℕ) (pos:0<δ):ratioRound s δ≤n ↔ 2^1000*s≤n^1000*δ:=by
  rw [ratioRound,dif_pos pos];constructor
  · intro le;exact (Nat.find_spec (quotient_exists s δ pos)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 1000))
  · exact Nat.find_min' (quotient_exists s δ pos)

theorem ratio_cap (s δ:ℕ) (pos:0<δ):ratioRound s δ≤2^((s/δ).log2/1000+2):=by
  let R:=s/δ;let lam:=R.log2
  have upper:R+1≤2^(lam+1):=by change R<2^(R.log2+1);rw [Nat.log2_eq_log_two];exact Nat.lt_pow_succ_log_self (by decide) _
  have up:s≤(R+1)*δ:=((Nat.div_lt_iff_lt_mul pos).mp (by exact Nat.lt_succ_self (s/δ))).le
  apply (rounded_ratio s δ _ pos).mpr
  calc 2^1000*s≤2^1000*((R+1)*δ):=Nat.mul_le_mul_left _ up
       _=(2^1000*(R+1))*δ:=by ring
       _≤(2^(lam/1000+2))^1000*δ:=by
         apply Nat.mul_le_mul_right
         apply (Nat.mul_le_mul_left (2^1000) upper).trans
         rw [←pow_add,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)

def degree (s δ:ℕ):ℕ:=max δ (ratioRound s δ)

theorem active_conditions (s δ depth E:ℕ) (pos:0<δ) (large:6≤(s/δ).log2)
    (active:leafThreshold s (s/δ).log2<E):
    let a:=NativePrinted.exponent (s/δ).log2 depth
    2*(classes a)^2*degree s δ≤E ∧ 2^a*classes a≤E ∧ 2*2^a≤degree s δ:=by
  let R:=s/δ;let lam:=R.log2;let a:=NativePrinted.exponent lam depth;let root:=lam.sqrt
  have lg:6≤lam:=large
  have ratio:2^lam≤R:=by
    rw [show lam=Nat.log 2 R from Nat.log2_eq_log_two]
    apply Nat.pow_log_le_self;intro z;have l:6≤R.log2:=lg;rw [z] at l;exact (by decide:¬6≤Nat.log2 0) l
  have one:1≤δ:=pos
  have sd:R*δ≤s:=Nat.div_mul_le_self s δ
  have facts:=File.active_grid s δ depth E (by omega) active
  have C:classes a=64^(2*a):=by unfold classes W;rw [two_mul,pow_add]
  have cp:(classes a)^2=2^(24*a):=by
    rw [C,show 64=(2:ℕ)^6 by decide,←pow_mul,←pow_mul];congr 1;omega
  have grid:2^a*classes a≤E:=C ▸ facts.2.1
  have cell:(2^a)^1000≤R:=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity:0<(64:ℕ)^(2*a))) _).trans facts.1
  have side:2*2^a≤ratioRound s δ:=by
    apply (Nat.pow_le_pow_iff_left (by decide:1000≠0)).mp
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_pow]
    calc 2^1000*(2^a)^1000*δ≤2^1000*R*δ:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cell)
         _≤2^1000*s:=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ sd
         _≤(ratioRound s δ)^1000*δ:=(rounded_ratio s δ _ pos).mp le_rfl
  have az:131072*a≤4*lam:=File.scaled_exponent lam depth
  have small:(classes a)^2*root≤2^(24*a+lam/2):=by
    rw [cp,pow_add];exact Nat.mul_le_mul_left _ (root_log lam lg)
  have sizes (z:ℕ) (h:z≤2^(lam/1000+2)):2*(classes a)^2*z*root≤R:=by
    calc 2*(classes a)^2*z*root=2*((classes a)^2*root)*z:=by ring
         _≤2*2^(24*a+lam/2)*2^(lam/1000+2):=Nat.mul_le_mul (Nat.mul_le_mul_left 2 small) h
         _≤2^lam:=by
           rw [←pow_succ',←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
         _≤R:=ratio
  have rootbranch:2*(classes a)^2*δ*root≤s:=by
    calc 2*(classes a)^2*δ*root=2*((classes a)^2*root)*δ:=by ring
         _≤(2*2^(24*a+lam/2))*δ:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 small)
         _≤2^lam*δ:=by rw [←pow_succ'];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
         _≤s:=(Nat.mul_le_mul_right _ ratio).trans sd
  have bigger:2*(classes a)^2*degree s δ*root≤s:=by
    rcases le_total δ (ratioRound s δ) with l|l
    · rw [degree,max_eq_right l];exact (sizes _ (ratio_cap s δ pos)).trans (Nat.div_le_self s δ)
    · rw [degree,max_eq_left l];exact rootbranch
  have rootpos:0<root:=Nat.sqrt_pos.mpr (by omega)
  have under:2*(classes a)^2*degree s δ≤s/root:=(Nat.le_div_iff_mul_le rootpos).mpr bigger
  have threshold:s/root≤leafThreshold s lam:=by apply Nat.div_le_div_right;change s≤s+root-1;omega
  exact ⟨under.trans (threshold.trans active.le),grid,side.trans (le_max_right ..)⟩

end Paper7.NativePhysicalSlots.Packing
#print axioms Paper7.NativePhysicalSlots.Packing.active_conditions
