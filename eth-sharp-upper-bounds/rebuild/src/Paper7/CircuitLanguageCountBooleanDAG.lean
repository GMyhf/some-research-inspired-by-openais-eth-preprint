import Paper7.NativeBooleanStandardCounts

/-! Exact circuit SAT counting for the canonical one-bit file. Each
relative index names an existing input port or earlier gate under Valid. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.BooleanDAG
open NativeBoolean ReductionLanguages FinitePrecision

def operation (s : ℕ→Bool):Op→Bool
  | .constant b=>b
  | .add i j=>xor (s i) (s j)
  | .sub i j=>xor (s i) (s j)
  | .mul i j=>s i && s j
def step (s : ℕ→Bool) (op : Op):ℕ→Bool | 0=>operation s op | i+1=>s i
def inputs (n : ℕ) (x : Fin n→Bool) (i : ℕ):=((inputPorts n)[i/18]?).elim false x
def eval (n : ℕ) (ops : List Op) (x : Fin n→Bool):=(ops.foldl step (inputs n x)) 0

theorem record (op : Op) (s : ℕ→Bool):
    op.value (fun i=>bit (R:=Word 1) (s i))=bit (operation s op):=by
  cases op with
  | constant b=>rfl
  | add i j=>cases a:s i <;>cases b:s j <;>simp [Op.value,operation,bit,a,b]; decide
  | sub i j=>cases a:s i <;>cases b:s j <;>simp [Op.value,operation,bit,a,b]; decide
  | mul i j=>cases a:s i <;>cases b:s j <;>simp [Op.value,operation,bit,a,b]
theorem executed (ops : List Op) (s : ℕ→Bool):
    NativeBoolean.run ops (fun i=>bit (R:=Word 1) (s i))=fun i=>bit (ops.foldl step s i):=by
  induction ops generalizing s with
  | nil=>rfl
  | cons o os ih=>
    have one:NativeBoolean.step (fun i=>bit (R:=Word 1) (s i)) o=fun i=>bit (step s o i):=by
      funext i;cases i with | zero=>exact record o s | succ i=>rfl
    change NativeBoolean.run os _=_
    rw [one,ih];rfl

theorem semantic (n : ℕ) (ops : List Op) (x : Fin n→Bool):
    Evaluation.valueOne n ops x=1↔eval n ops x=true:=by
  have start:NativeBoolean.initial (R:=Word 1) (inputPorts n) x=fun i=>bit (inputs n x i):=by
    funext i;unfold NativeBoolean.initial inputs
    cases h:(inputPorts n)[i/18]? <;>rfl
  rw [Evaluation.valueOne,start,executed]
  change bit (R:=Word 1) (eval n ops x)=1↔_
  cases eval n ops x <;> decide

noncomputable def count (n : ℕ) (ops : List Op):=Nat.card {x : Fin n→Bool // eval n ops x=true}
theorem original : ∃f : Input→ℕ,SharpP f ∧ ∀D : Description,D.precision=1→Valid (Evaluation.base D.inputs) D.body→
    f (BinaryCode.query D)=count D.inputs D.body:=by
  obtain ⟨f,h,works⟩:=StandardCount.sharp_original
  refine ⟨f,h,fun D prec ok=>(works D prec ok).trans (Nat.card_congr ?_)⟩
  exact Equiv.subtypeEquivRight (semantic D.inputs D.body)

end Paper7.CircuitLanguages.Preparation.CountCompiler.BooleanDAG
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.BooleanDAG.original

