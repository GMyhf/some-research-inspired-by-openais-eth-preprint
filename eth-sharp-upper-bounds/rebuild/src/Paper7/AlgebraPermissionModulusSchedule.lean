import Paper7.AlgebraPermissionModulusFold
import Mathlib.Data.Nat.Log

/-! Recover the original residue extension degree solely from the edge
count. The binary upper bound used for mask enumeration is a fixed
polynomial of the original input, including the small edge counts. -/
namespace Paper7.PermissionModulusSchedule
open PermissionModulusFold
def edges (s:ℕ):=max 2 s
def log_ (s:ℕ):=Nat.clog 2 (edges s)
def degree (s:ℕ):=4*log_ s
def width (s:ℕ):=4*(s+2)
def count (s:ℕ):=(2*(s+2))^4
theorem bounds (s:ℕ):2≤edges s ∧ edges s≤s+2 ∧ 0<log_ s ∧ log_ s≤s+2:=by
  have lo:2≤edges s:=Nat.le_max_left _ _;have hi:edges s≤s+2:=max_le (by omega) (by omega)
  have pos:0<log_ s:=Nat.clog_pos (by decide) lo
  have up:log_ s≤edges s:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr Nat.lt_two_pow_self.le
  exact ⟨lo,hi,pos,up.trans hi⟩
theorem highest (s:ℕ):
    (edges s-1).testBit (log_ s-1)=true ∧ ∀j,log_ s≤j → (edges s-1).testBit j=false:=by
  let u:=edges s;let L:=log_ s;let j:=L-1
  have uPos:2≤u:=(bounds s).1;have p:0<L:=(bounds s).2.2.1
  have eq:j+1=L:=by unfold j;omega
  have lt:2^j<u:=(Nat.lt_clog_iff_pow_lt (by decide:1<2)).mp (show j<L by omega)
  have up:u≤2^L:=Nat.le_pow_clog (by decide) _
  have bits:2^j≤u-1 ∧ u-1<2*(2^j):=by
    have next_:u≤2^j*2:=by rw [←pow_succ,eq];exact up
    omega
  have zpos:0<2^j:=by positivity
  have lo:1≤(u-1)/2^j:=(Nat.le_div_iff_mul_le zpos).mpr (by simpa only [one_mul] using bits.1)
  have hi:(u-1)/2^j<2:=(Nat.div_lt_iff_lt_mul zpos).mpr bits.2
  constructor
  · change (u-1).testBit j=true;rw [Nat.testBit_eq_decide_div_mod_eq,show (u-1)/2^j=1 by omega];decide
  · intro k hk;apply Nat.testBit_lt_two_pow
    have bound:2^L≤2^k:=Nat.pow_le_pow_right (by decide) hk
    change u-1<_;omega

theorem capacity (s:ℕ):2^(degree s)≤count s ∧ degree s≤width s ∧ 0<degree s ∧ edges s-1<count s:=by
  let u:=edges s;let L:=log_ s;let j:=L-1
  have p:0<L:=(bounds s).2.2.1;have ehi:u≤s+2:=(bounds s).2.1
  have eq:j+1=L:=by unfold j;omega
  have lt:2^j<u:=(Nat.lt_clog_iff_pow_lt (by decide:1<2)).mp (show j<L by omega)
  have powBound:2^L≤2*(s+2):=by rw [←eq,pow_succ];omega
  have pow4:2^(degree s)=(2^L)^4:=by change 2^(4*L)=_;rw [Nat.mul_comm 4 L,pow_mul]
  have maxL:= (bounds s).2.2.2
  have one:2*(s+2)≤(2*(s+2))^4:=Nat.le_self_pow (by decide) _
  refine ⟨pow4 ▸ Nat.pow_le_pow_left powBound 4,Nat.mul_le_mul_left 4 maxL,Nat.mul_pos (by decide) p,?_⟩
  unfold count;change u-1<_;omega

def flag (s L:ℕ):Bool:=decide (0<L) && (edges s-1).testBit (L-1) &&
  fold (· && ·) true (fun j=>if L≤j then !(edges s-1).testBit j else true) (width s)
theorem flag_exact (s L:ℕ) (limit:L≤s+2):flag s L=true ↔ L=log_ s:=by
  have ⟨top,high⟩:=highest s
  have lPos:0<log_ s:=(bounds s).2.2.1;have lEnd:log_ s≤s+2:=(bounds s).2.2.2
  simp only [flag,Bool.and_eq_true,decide_eq_true_eq,all_]
  constructor
  · rintro ⟨⟨pos,bit⟩,clean⟩
    by_contra ne
    rcases lt_or_gt_of_ne ne with prev|later
    · have here:log_ s-1<width s:=by unfold width;omega
      have z:=clean _ here;rw [if_pos (show L≤log_ s-1 by omega),top] at z;contradiction
    · rw [high (L-1) (by omega)] at bit;contradiction
  · rintro rfl;refine ⟨⟨lPos,top⟩,?_⟩;intro j _;split_ifs with above
    · rw [high j above];rfl
    · rfl
#print axioms capacity
#print axioms flag_exact
end Paper7.PermissionModulusSchedule
