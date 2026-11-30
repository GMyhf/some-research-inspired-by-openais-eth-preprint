import Paper7.NormalBarrierSparseWalshCIBitRows
import Paper7.NativeBinaryBitwise

/-! Numeric results are read back from the executed Boolean row
interpreter. The input cells encode the two actual unsigned integers
in consecutive little-endian registers. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Register
open BitRows NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat

def memory (w x y : ℕ) (i : ℤ) : Bool :=
  if i.toNat<w then x.testBit i.toNat else y.testBit (i.toNat-w)

theorem input (w x y : ℕ) :
    view (memory w x y) 0 w=BitStream.low w x [] ∧ view (memory w x y) w w=BitStream.low w y [] := by
  constructor
  · apply (low_at ..).2;intro i;simp only [memory,Nat.zero_add,Int.toNat_natCast,if_pos i.isLt]
  · apply (low_at ..).2;intro i
    simp only [memory,Int.toNat_natCast,if_neg (by omega : ¬w+i.val<w),Nat.add_sub_cancel_left]

def digits : List Bool→ℕ
  | []=>0
  | b::bs=>2*digits bs+if b then 1 else 0

theorem low_read (w x : ℕ) (fits : x<2^w) : digits (BitStream.low w x [])=x := by
  induction w generalizing x with
  | zero=>simp only [pow_zero] at fits;change 0=x;omega
  | succ w ih=>
    simp only [BitStream.low,digits,ih (x/2) (by rw [pow_succ] at fits;omega)]
    by_cases h:x%2=1 <;> simp [h] <;> omega

def execute (op : BitRows.Op) (w x y : ℕ) := rows 0 (memory w x y) (BitRows.code op w)

def add (w x y : ℕ) := digits (view (execute .add w x y) (dest w) w)
def sub (w x y : ℕ) := digits (view (execute .sub w x y) (dest w+w) w)
def mul (w x y : ℕ) := digits (view (execute .mul w x y) (acc (dest w) w w) w)
def less (w x y : ℕ) := execute .lt w x y (dest w)
def divrem (w x y : ℕ) :=
  let m:=execute .divrem w x y
  (digits (view m (PermissionDivisionSweep.qslot w (dest w) w) w),
   digits (view m (PermissionDivisionSweep.rslot w (dest w) w) w))

theorem add_read (w x y : ℕ) (z : x+y<2^w) : add w x y=x+y := by
  obtain ⟨a,b⟩:=input w x y
  rw [←encode_cast] at a b
  have h:=BitRows.add_value w _ _ _ a b
  rw [←Nat.cast_add,encode_cast] at h
  exact (congrArg digits h).trans (low_read w _ z)

theorem sub_read (w x y : ℕ) (order_ : y≤x) (z : x<2^w) : sub w x y=x-y := by
  obtain ⟨a,b⟩:=input w x y
  rw [←encode_cast] at a b
  have h:=BitRows.sub_value w _ _ _ a b
  rw [←Nat.cast_sub order_,encode_cast] at h
  exact (congrArg digits h).trans (low_read w _ ((Nat.sub_le ..).trans_lt z))

theorem mul_read (w x y : ℕ) (z : x*y<2^w) : mul w x y=x*y := by
  obtain ⟨a,b⟩:=input w x y
  rw [←encode_cast] at a b
  have h:=BitRows.mul_value w _ _ _ a b
  rw [←Nat.cast_mul,encode_cast] at h
  exact (congrArg digits h).trans (low_read w _ z)

theorem less_read (w x y : ℕ) (a : x<2^w) (b : y<2^w) : less w x y=decide (x<y) :=
  NativeBinary.less_value w 0 w (dest w) x y _ (by dsimp [dest];omega) (by dsimp [dest];omega) a b (input ..).1 (input ..).2

theorem divrem_read (w x y : ℕ) (a : x<2^w) (b : y<2^w) (pos : 0<y) : divrem w x y=(x/y,x%y) := by
  obtain ⟨q,r⟩:=BitRows.division w x y pos a b _ (input ..).1 (input ..).2
  simp only [divrem,execute,q,r,low_read w _ ((Nat.div_le_self ..).trans_lt a),low_read w _ ((Nat.mod_le ..).trans_lt a)]

theorem copy_read (w x y : ℕ) : view (execute .copy w x y) (dest w) w=BitStream.low w x [] :=
  (copy_value w 0 (dest w) _ (Or.inl (by dsimp [dest];omega))).trans (input ..).1

end Paper7.NormalBarrier.SparseWalshCI.Register
#print axioms Paper7.NormalBarrier.SparseWalshCI.Register.add_read
#print axioms Paper7.NormalBarrier.SparseWalshCI.Register.divrem_read
