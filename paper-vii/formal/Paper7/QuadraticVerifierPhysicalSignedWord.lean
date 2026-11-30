import Paper7.QuadraticVerifierPhysicalWalshSingle
import Paper7.NativeBinaryArithmeticCall
import Paper7.NativeBinaryCopy

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open FinitePrecision

def natAmount : Power→ℕ
  | none=>0
  | some e=>2^e
theorem nat_amount (w : Power):(natAmount w : ℤ)=amount w:=by cases w <;>simp [natAmount,amount]
theorem amount_bit (w : Power) (i : ℕ):(natAmount w).testBit i=digit w i:=by
  cases w with
  | none=>simp [natAmount,digit]
  | some e=>
    by_cases same:e=i
    · subst i;simp [natAmount,digit]
    · simp [natAmount,digit,same,Nat.testBit_two_pow_of_ne same]

theorem digit_out {w : Power} {n i : ℕ} (cap:limited w n) (big:n < i):digit w i=false:=by
  have ne:w≠some i:=fun q=>big.not_ge (cap i q)
  simp [digit,ne]

def extended (N mag j : Term k):Formula k:=whenLT j (successor N) (memoryBit mag j) (.fixed false)

theorem extended_value (N mag j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst : ℕ) (w : Power)
    (bits:Bits m dst (mag.eval v) (N.eval v+1) w) (cap:limited w (N.eval v)):
    (extended N mag j).Yields v m dst ((natAmount w).testBit (j.eval v)):=by
  rw [amount_bit]
  apply branch_yields
  · intro yes
    change (j.eval v+1)-(N.eval v+1)=0 at yes
    exact memory_bit mag j v m dst _ w bits (by omega)
  · intro no
    change (j.eval v+1)-(N.eval v+1)≠0 at no
    rw [digit_out cap (by omega)];exact fixed_yields _ ..

def materialize (W N mag dest : Term k):Family k:=line W dest (extended N.up.up.up mag.up.up.up (column k))

theorem materialized (W N mag dest : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (w : Power)
    (bits:Bits old (dest.eval v) (mag.eval v) (N.eval v+1) w) (cap:limited w (N.eval v)):
    let m:=rows 0 old ((materialize W N mag dest).rows v)
    NativeBinary.view m (dest.eval v) (W.eval v)=NativeBinary.encode (W.eval v) ((natAmount w:ℕ):Word (W.eval v)) ∧ agree (dest.eval v) m old:=by
  have z:=written W dest _ v old ((natAmount w).testBit) (by
    intro m prior j _;let V:=env v 0 0 j
    have call_:=extended_value N.up.up.up mag.up.up.up (column k) V m (dest.eval v+j) w
      (by rw [show mag.up.up.up.eval V=mag.eval v from raised ..,show N.up.up.up.eval V=N.eval v from raised ..];exact retain bits prior (Nat.le_add_right ..))
      (by rwa [show N.up.up.up.eval V=N.eval v from raised ..])
    simpa only [V,(selections v 0 0 j).2.2] using call_)
  refine ⟨?_,z.2⟩
  rw [NativeBinary.view_ofFn,NativeBinary.encode_cast,NativeBinary.low_digits]
  exact congrArg List.ofFn (funext (fun i=>z.1 i.val i.isLt))

def codeOp (c : F):Fin 4:=if c=0 then 1 else 2
theorem signed_cast (c : F) (z : ℤ) (w : Power) (W : ℕ):
    NativeBinary.opValue (codeOp c) (z:Word W) (z:Word W) ((natAmount w:ℕ):Word W)=((z+QuadraticVerifier.phase c*amount w:ℤ):Word W):=by
  rw [←nat_amount];rcases field_zero_or_one c with bit|bit <;>rw [bit] <;>simp [codeOp,NativeBinary.opValue,NativeBinary.four,QuadraticVerifier.phase,sub_eq_add_neg]

def field (sign j : Term k):Formula k:=whenEq j (.constant 1) (binary (fun x _=>!x) (.bit sign) (.fixed false))
  (whenEq j (.constant 2) (.bit sign) (.fixed false))

theorem field_value (sign j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst : ℕ) (c : F)
    (within:sign.eval v<dst) (read_:m (sign.eval v)=Tape.bit c):
    (field sign j).Yields v m dst (decide (j.eval v=(codeOp c).val)):=by
  have z:=bit_yields sign v m within read_;have neg:=binary_results (fun x _=>!x) _ _ z (fixed_yields false v m dst)
  have both:=lift_eq j (.constant 1) _ _ neg (lift_eq j (.constant 2) _ _ z (fixed_yields false v m dst))
  refine ⟨both.1,both.2.trans ?_⟩
  rcases field_zero_or_one c with h|h <;>by_cases eq1:j.eval v=1 <;>by_cases eq2:j.eval v=2 <;>simp [Term.eval,h,codeOp,Tape.bit,eq1,eq2]

def writeOpcode (sign dest : Term k):Family k:=line (.constant 4) dest (field sign.up.up.up (column k))
theorem opcode_value (sign dest : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (c : F)
    (fits:sign.eval v<dest.eval v) (read_:old (sign.eval v)=Tape.bit c):
    let m:=rows 0 old ((writeOpcode sign dest).rows v)
    (∀j<4,m (dest.eval v+j:ℕ)=decide (j=(codeOp c).val)) ∧ agree (dest.eval v) m old:=by
  refine written (.constant 4) dest (field sign.up.up.up (column k)) v old (fun j=>decide (j=(codeOp c).val)) ?_
  intro m prior j _;let V:=env v 0 0 j
  have sign_:sign.up.up.up.eval V=sign.eval v:=raised ..
  have output:=field_value sign.up.up.up (column k) V m (dest.eval v+j) c (by rw [sign_];omega) (by rw [sign_];exact (prior _ fits).symm.trans read_)
  simpa only [V,(selections v 0 0 j).2.2] using output

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.materialized
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.signed_cast

