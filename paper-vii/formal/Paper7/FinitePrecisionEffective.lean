import Paper7.FinitePrecisionWord
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Low-bit demands of actual finite-word primitives, including canonical
zero extension and modular division at a specified denominator valuation. -/

namespace Paper7.EffectivePrecision

open FinitePrecision

def trim (h n : ℕ) := n % 2^h

theorem trim_trim {h k : ℕ} (hk : h≤k) (n : ℕ) : trim h (trim k n)=trim h n :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hk)

theorem cast_trim {h k : ℕ} (hk : h≤k) (n : ℕ) : ((trim k n : ℕ) : Word h)=(n : Word h) := by
  apply ZMod.val_injective
  simpa only [ZMod.val_natCast,trim] using trim_trim hk n

theorem narrow_val {h w : ℕ} (hh : h≤w) (x : Word w) : narrow hh x=(x.val : Word h) := by
  conv_lhs => rw [←ZMod.natCast_zmod_val x]
  exact map_natCast _ _

theorem narrow_inverse {h w : ℕ} (hh : h≤w) (x : Word w) (hx : IsUnit x) :
    narrow hh (Ring.inverse x)=Ring.inverse (narrow hh x) := by
  have he : narrow hh (Ring.inverse x)*narrow hh x=1 := by
    rw [←map_mul,Ring.inverse_mul_cancel _ hx,map_one]
  simpa using (Ring.eq_mul_inverse_iff_mul_eq _ (1 : Word h) _ (hx.map (narrow hh))).mpr he

theorem publicShift_nat (h a n : ℕ) :
    publicShift h a (n : Word (a+h))=(n /2^a : ℕ) := by
  unfold publicShift
  rw [ZMod.val_natCast,pow_add,Nat.mod_mul_right_div_self]
  exact cast_trim le_rfl _

theorem narrow_shift {h w : ℕ} (hh : h≤w) (a : ℕ) (x : Word (a+w)) :
    narrow hh (publicShift w a x)=publicShift h a (narrow (Nat.add_le_add_left hh a) x) := by
  rw [narrow_val (Nat.add_le_add_left hh a),publicShift_nat]
  change narrow hh ((x.val/2^a:ℕ) : Word w)=_
  exact map_natCast _ _

def zeroExtend (p w : ℕ) (x : Word p) : Word w := (x.val : ℕ)

theorem zeroExtend_low (p w h : ℕ) (hw : h≤w) (x : Word p) :
    narrow hw (zeroExtend p w x)=((narrow (min_le_right h p) x).val : Word h) := by
  rw [zeroExtend,map_natCast,narrow_val,ZMod.val_natCast]
  by_cases hp : h≤p
  · rw [min_eq_left hp]
    exact (cast_trim le_rfl _).symm
  · rw [min_eq_right (by omega),Nat.mod_eq_of_lt x.val_lt]

noncomputable def valuedDiv (w a : ℕ) (n s : Word (a+w)) : Word w :=
  publicShift w a n*Ring.inverse (publicShift w a s)

theorem narrow_valuedDiv {h w : ℕ} (hh : h≤w) (a : ℕ) (n s : Word (a+w))
    (hs : IsUnit (publicShift w a s)) :
    narrow hh (valuedDiv w a n s)=
      valuedDiv h a (narrow (Nat.add_le_add_left hh a) n) (narrow (Nat.add_le_add_left hh a) s) := by
  simp only [valuedDiv,map_mul,narrow_inverse hh _ hs,narrow_shift]

inductive RingOp where
  | add | sub | mul

def RingOp.eval {R : Type} [Ring R] : RingOp→R→R→R
  | .add => (·+·)
  | .sub => (·-·)
  | .mul => (·*·)

theorem RingOp.map_eval {R S : Type} [Ring R] [Ring S] (φ : R→+*S) (op : RingOp) (x y : R) :
    φ (op.eval x y)=op.eval (φ x) (φ y) := by cases op <;> simp [RingOp.eval]

inductive Op where
  | ring (w : ℕ) (op : RingOp)
  | inverse (w : ℕ)
  | extend (p w : ℕ)
  | shift (a w : ℕ)
  | division (a w : ℕ)

def Op.width : Op→ℕ
  | .ring w _ | .inverse w | .extend _ w | .shift _ w | .division _ w => w

/-- Operands ignored by unary primitives have demand zero. -/
def Op.inputs : Op→ℕ→ℕ×ℕ
  | .ring _ _, h => (h,h)
  | .inverse _, h => (h,0)
  | .extend p _, h => (min h p,0)
  | .shift a _, h => (a+h,0)
  | .division a _, h => (a+h,a+h)

/-- The same table builds the full and truncated semantics at their
respective widths. The legality of partial primitives is checked separately. -/
noncomputable def Op.table (h : ℕ) : Op→ℕ→ℕ→Word h
  | .ring _ op, x, y => op.eval (x : Word h) (y : Word h)
  | .inverse _, x, _ => Ring.inverse (x : Word h)
  | .extend p _, x, _ => zeroExtend p h (x : Word p)
  | .shift a _, x, _ => publicShift h a (x : Word (a+h))
  | .division a _, x, s => valuedDiv h a (x : Word (a+h)) (s : Word (a+h))

def Op.legal : Op→ℕ→ℕ→Prop
  | .ring _ _, _, _ | .extend _ _, _, _ => True
  | .inverse w, x, _ => IsUnit (x : Word w)
  | .shift a w, x, _ => 2^a∣(x : Word (a+w)).val
  | .division a w, x, s => 2^a∣(x : Word (a+w)).val ∧ 2^a∣(s : Word (a+w)).val ∧
      IsUnit (publicShift w a (s : Word (a+w)))

theorem Op.table_trim (op : Op) (h x y : ℕ) :
    op.table h (trim (op.inputs h).1 x) (trim (op.inputs h).2 y)=op.table h x y := by
  cases op with
  | ring w o => simp [Op.table,Op.inputs,cast_trim le_rfl]
  | inverse w => simp [Op.table,Op.inputs,cast_trim le_rfl]
  | extend p w =>
    change zeroExtend p h ((trim (min h p) x:ℕ):Word p)=zeroExtend p h (x:Word p)
    simp only [zeroExtend,ZMod.val_natCast]
    unfold trim
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (min_le_right h p)))]
    by_cases hp : h≤p
    · rw [min_eq_left hp]
      exact (cast_trim le_rfl _).trans (cast_trim hp _).symm
    · rw [min_eq_right (by omega)]
  | shift a w => simp [Op.table,Op.inputs,cast_trim le_rfl]
  | division a w => simp [Op.table,Op.inputs,cast_trim le_rfl]

theorem Op.adequate (op : Op) {h : ℕ} (hh : h≤op.width) (x y : ℕ) (ok : op.legal x y) :
    narrow hh (op.table op.width x y)=op.table h (trim (op.inputs h).1 x) (trim (op.inputs h).2 y) := by
  rw [op.table_trim]
  cases op with
  | ring w o => exact (o.map_eval (narrow hh) (x : Word w) (y : Word w)).trans (by simp [Op.table])
  | inverse w =>
    change narrow (show h≤w from hh) (Ring.inverse (x : Word w))=Ring.inverse (x : Word h)
    rw [narrow_inverse _ _ ok,map_natCast]
  | extend p w => exact map_natCast (narrow hh) _
  | shift a w =>
    change narrow (show h≤w from hh) (publicShift w a (x : Word (a+w)))=_
    rw [narrow_shift,map_natCast];rfl
  | division a w =>
    change narrow (show h≤w from hh) (valuedDiv w a (x : Word (a+w)) (y : Word (a+w)))=_
    rw [narrow_valuedDiv _ a _ _ ok.2.2,map_natCast,map_natCast];rfl

theorem state_card (h : ℕ) : Fintype.card (Word h)=2^h := ZMod.card _

#print axioms zeroExtend_low
#print axioms narrow_valuedDiv
#print axioms Op.adequate
#print axioms Op.table_trim

end Paper7.EffectivePrecision
