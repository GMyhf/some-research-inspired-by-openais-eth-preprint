import Paper7.NormalBarrierTracePhysicalClock
import Paper7.NativeValueTotalFile

/-! U3's forward theorem for any collection of typed native operations.
Each call contains its actual public descriptor, operand representations
and any legality certificate. A uniform ordinary evaluator is required
for the complete reply, including the rejection/acceptance tag. The
physical dispatcher, storage update, source construction and output
are also supplied as real polynomial multi-tape programs. -/
noncomputable section
namespace Paper7.GenericNative
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NormalBarrier
attribute [local irreducible] Prints Computes

structure Primitives where
  Ty : Type
  Value : Ty → Type
  Call : Type
  outputType : Call → Ty
  descriptor : Call → Word
  encode : (t : Ty) → Value t → Word
  legal : Call → Prop
  checked : Call → Bool
  sound : ∀c,checked c=true → legal c
  value : (c : Call) → Value (outputType c)
  check_machine : Prints descriptor (fun c => [checked c])
  eval_machine : Prints descriptor (fun c =>
    if checked c then true::encode (outputType c) (value c) else [false])

def Primitives.reply (P : Primitives) (c : P.Call) : Word :=
  if P.checked c then true::P.encode (P.outputType c) (P.value c) else [false]

theorem checked_reply (P : Primitives) (c : P.Call) (valid : P.checked c=true) :
    P.legal c ∧ P.reply c=true::P.encode (P.outputType c) (P.value c) := by
  exact ⟨P.sound c valid,by simp [Primitives.reply,valid]⟩

/-- Dispatching may depend on the whole actual state; its own ordinary
machine pays for that dependence, for addressing and for certificate reads. -/
theorem one_step {α : Type} (P : Primitives) (source next : α → Word) (call : α → P.Call)
    (prepare : Prints source (P.descriptor ∘ call))
    (commit : Prints (fun a => pair (P.reply (call a)) (source a)) next) :
    Prints source next := by
  have actual : Prints source (P.reply ∘ call) := prepare.then_ (P.eval_machine.reindex call)
  exact actual.concurrent.then_ commit

/-- A polynomial actual iteration count turns the genuine traced
controller into an ordinary polynomial-time file program. -/
theorem polynomial_factor {α : Type} {src out : α → Word} {n : α → ℕ}
    (run : TraceClock.Runs src out n) (A b : ℕ)
    (count : ∀a,n a≤A*((src a).length+1)^b) : Prints src out := by
  obtain ⟨D,o,C,c,exec⟩ := run
  have bound : PolyBound (fun L => (A*(L+1)^b+1)*(C*(L+1)^c+1)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨B,d,poly⟩ := bound
  apply NativeValueOracle.Capped.totalize
  unfold Computes
  refine ⟨D,o,B,d,?_⟩
  intro a
  obtain ⟨t,ht,actual⟩ := exec a
  let L := (src a).length
  have small := count a
  have time : n a*(C*(L+1)^c)≤(A*(L+1)^b+1)*(C*(L+1)^c+1) :=
    Nat.mul_le_mul (small.trans (Nat.le_succ _)) (Nat.le_succ _)
  have room : C*(L+1)^c≤(A*(L+1)^b+1)*(C*(L+1)^c+1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  exact ⟨t,ht.trans (time.trans (poly L)),space_mono actual (room.trans (poly L))⟩

/-- Full given-program simulation, with one actual uniform evaluator
for the declared operation family. No whole-run evaluator is assumed. -/
theorem execution {α : Type} (P : Primitives) (source out : α → Word)
    (n : α → ℕ) (state : α → ℕ → Word) (positive : ∀a,0<n a)
    (A b B d : ℕ) (steps : ∀a,n a≤A*((source a).length+1)^b)
    (storage : ∀a j,j≤n a→(state a j).length≤B*((source a).length+1)^d)
    (boot : Prints source (fun a => state a 0))
    (finish : Prints (fun a => state a (n a)) out)
    (call : (a : α) × Fin (n a) → P.Call)
    (dispatch : Prints (TraceClock.from_ n state) (P.descriptor ∘ call))
    (commit : Prints (fun a => pair (P.reply (call a)) (TraceClock.from_ n state a))
      (TraceClock.into n state)) : Prints source out := by
  have stepper := one_step P _ _ call dispatch commit
  have repeated := TraceClock.repeated source out n (fun _ => 1) state positive (fun _ => Nat.zero_lt_one)
    B d storage boot finish (TraceClock.ordinary stepper)
  have same : TraceClock.Runs source out n := by simpa only [Nat.mul_one] using repeated
  exact polynomial_factor same A b steps

/-- The result has an actual multi-tape machine and charged output length,
not only a polynomial upper bound on an abstract number of operations. -/
theorem physical_output {α : Type} {source out : α → Word} (computed : Prints source out) :
    Computes source out ∧ ∃C e : ℕ,∀a,(out a).length≤C*((source a).length+1)^e :=
  ⟨computed.computes,computed.size_bound⟩

#print axioms one_step
#print axioms execution
#print axioms physical_output
end Paper7.GenericNative
