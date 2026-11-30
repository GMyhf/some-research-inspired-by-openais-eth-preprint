import Paper7.GlobalTaylorUniform
import Paper7.GlobalTaylorIsolation
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.Floor.Semiring

/-! Executable integer upper exponents for the actual denominator and
ordinary radius factor. They use the reduced rational ceiling. The
explicit binary width is sufficient at every integer target height. -/
noncomputable section
namespace Paper7.GlobalTaylor.Budget
open SharedCircuit Dyadic
variable {I:Type}

def digits (q:ℕ) (r:ℚ):ℕ:=q.size+(⌈r⌉₊:ℕ).size
def threshold (q:ℕ) (r:ℚ) (d H:ℕ):ℕ:=d*digits q r+(H+1).size
def scale (q:ℕ) (r:ℚ) (d H b:ℕ):ℕ:=max (threshold q r d H+(d+1)*padicValNat 2 q) (b+padicValNat 2 q)

theorem operand_width (q:ℕ) (r:ℚ): (q:ℚ)<2^q.size ∧ r<2^(⌈r⌉₊:ℕ).size:=by
  refine ⟨by exact_mod_cast Nat.lt_size_self q,?_⟩
  exact (Nat.le_ceil r).trans_lt (by exact_mod_cast Nat.lt_size_self (⌈r⌉₊:ℕ))

theorem enough (q:ℕ) (r:ℚ) (d H:ℕ) (hr:1≤r):
    (oddPart q:ℚ)^d*(r^d+(H:ℚ))<(2:ℚ)^threshold q r d H:=by
  have w:=operand_width q r
  have qo:(oddPart q:ℚ)≤q:=by exact_mod_cast Nat.div_le_self q (2^padicValNat 2 q)
  have pow_:1≤r^d:=one_le_pow₀ hr
  have one_:(H:ℚ)+1<(2:ℚ)^(H+1).size:=by exact_mod_cast Nat.lt_size_self (H+1)
  have box:((oddPart q:ℚ)*r)^d≤((2:ℚ)^digits q r)^d:=by
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith))
    rw [digits,pow_add];exact mul_le_mul (qo.trans w.1.le) w.2.le (by linarith) (by positivity)
  calc
    _≤((oddPart q:ℚ)*r)^d*((H:ℚ)+1):=by rw [mul_pow];nlinarith [mul_nonneg (show 0≤(oddPart q:ℚ)^d by positivity) (mul_nonneg (sub_nonneg.mpr pow_) (show 0≤(H:ℚ) by positivity))]
    _≤((2:ℚ)^digits q r)^d*((H:ℚ)+1):=mul_le_mul_of_nonneg_right box (by positivity)
    _<((2:ℚ)^digits q r)^d*2^(H+1).size:=mul_lt_mul_of_pos_left one_ (by positivity)
    _=_:=by rw [threshold,pow_add,Nat.mul_comm d (digits q r),pow_mul]

theorem threshold_pos (q:ℕ) (r:ℚ) (d H:ℕ):0<threshold q r d H:=by
  have hh:0<(H+1).size:=Nat.size_pos.mpr (by omega);dsimp [threshold];omega

theorem exponent_small (q:ℕ) (pos:0<q):padicValNat 2 q<q.size:=
  Nat.lt_size.mpr (Nat.le_of_dvd pos pow_padicValNat_dvd)

theorem scale_small (q:ℕ) (r:ℚ) (d H b:ℕ) (pos:0<q):scale q r d H b≤2*(d+1)*digits q r+b+(H+1).size:=by
  have e:padicValNat 2 q≤digits q r:=(exponent_small q pos).le.trans (Nat.le_add_right q.size _)
  have dd:=Nat.mul_le_mul_left (d+1) e
  unfold scale threshold;apply max_le <;>nlinarith

theorem local_den_width {n:ℕ} (v:Fin n→ℚ) (g:Gate I n) (B:ℕ)
    (h:∀x∈observed v g,x.den≤2^B):D v g≤2^(2*B):=by
  rw [two_mul,pow_add];cases g with
  | add a b|sub a b=>change 1≤_;exact Nat.mul_pos (by positivity) (by positivity)
  | mul a b=>exact Nat.mul_le_mul (h _ (by simp [observed])) (h _ (by simp [observed]))
  | inv a=>rw [D,pow_two];exact Nat.mul_le_mul (h _ (by simp [observed])) (h _ (by simp [observed]))

theorem Q_width {n:ℕ} (p:Program (Gate I) n) (B:ℕ) (h:∀x∈traceData p,x.den≤2^B):
    Q p≤2^(n*(2*B)):=by
  induction p with
  | empty=>simp [Q]
  | push p g ih=>
    rw [Nat.add_one_mul,pow_add];exact Nat.mul_le_mul (ih (fun x hx=>h x (List.mem_append_right _ hx)))
      (local_den_width _ g B (fun x hx=>h x (List.mem_append_left _ hx)))

theorem actual_width {n:ℕ} (p:Program (Gate I) n) (B:ℕ)
    (width:∀x∈traceData p,x.num.natAbs≤2^B ∧ x.den≤2^B):
    digits (Q p) (R p)≤n*(4*B+3)+3:=by
  have den:=Q_width p B (fun x hx=>(width x hx).2)
  have mass_ (x:ℚ) (hx:x∈traceData p):|x|≤(2:ℚ)^B:=(NativeRational.absolute_le_numerator x).trans (by exact_mod_cast (width x hx).1)
  have hl:prodL p≤(K B:ℚ)^n:=(uniform_prefix p _ B (fun x hx=>divides_lcm hx) mass_).2
  have r:R p≤(2:ℚ)^(1+n*(2*B+3)):=by
    rw [R,pow_add,pow_one,Nat.mul_comm n,pow_mul];apply mul_le_mul_of_nonneg_left _ (by decide);exact_mod_cast hl
  have rc:⌈R p⌉₊≤2^(1+n*(2*B+3)):=Nat.ceil_le.mpr (by exact_mod_cast r)
  have toSize {a u:ℕ} (h:a≤2^u):a.size≤u+1:=Nat.size_le.mpr (by
    rw [pow_succ]
    have hp:0<2^u:=by positivity
    omega)
  have a:=toSize den;have b:=toSize rc;unfold digits;nlinarith

end Paper7.GlobalTaylor.Budget
#print axioms Paper7.GlobalTaylor.Budget.enough
#print axioms Paper7.GlobalTaylor.Budget.actual_width
