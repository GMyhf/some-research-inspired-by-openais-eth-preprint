import Paper7.NativeAKSFile
import Paper7.CircuitBlocksBoundaryPlainPlan
import Paper7.NativeGraphRawFrame

noncomputable section
namespace Paper7.NativeAKSRawFrame
open NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def bound (n:Term h):Term h:=n.plus (.constant 1)
def plan (n:Term h):Plan h:=NativeGraphFrame.frame (by decide:1≤252)
  (fun i=>NativeGraphFrame.unary (by decide:1≤252) i n) (interval (.constant 0) n)

theorem framed (n:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (xs:List Bool)
    (size:n.eval v=xs.length) (raw:view m 0 xs.length=xs):
    text_ ((bound n).eval v) m ((bound n).eval v) (plan n) v=
      Fields.bits (RawFamily.binarySource (by decide:1≤252) (NativeAKSFile.params xs.length) xs):=by
  have value:(bound n).eval v=n.eval v+1:=rfl
  have data:=interval_ (Term.constant 0) n ((bound n).eval v) v m ((bound n).eval v)
    (by omega) (by change 0+n.eval v≤_;omega)
  change text_ _ m _ (interval (Term.constant 0) n) v=view m 0 (n.eval v) at data
  rw [size,raw] at data
  have args_:(fun _:Fin 1=>n.eval v)=NativeAKSFile.params xs.length:=by funext i;fin_cases i;exact size
  have result:=NativeGraphFrame.framed (by decide:1≤252) (fun _=>n) (interval (.constant 0) n) v m
    ((bound n).eval v) ((bound n).eval v) (fun _=>by change n.eval v≤(bound n).eval v;omega)
  rw [data,args_] at result
  exact result

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun M=>C*(M+1)^e) ∧
      ∀xs:List Bool,f (Fields.word xs)=RawFamily.binarySource (by decide:1≤252) (NativeAKSFile.params xs.length) xs:=by
  let n:Term 1:=.var 0
  obtain ⟨D,o,f,C,e,run_,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty (plan n) (bound n) (bound n)
  refine ⟨D,o,f,C,e,run_,?_⟩
  intro xs
  let v:=fun _:Fin 1=>(Fields.word xs).1
  have size:n.eval v=xs.length:=rfl
  have full:=framed n v (memory xs) xs size (memory_view xs)
  have result:=out (Fields.word xs) (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  simp only [Fields.bits_word,Family.rows,rows] at result
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (result.trans full)).trans (Fields.word_bits _))

end Paper7.NativeAKSRawFrame
#print axioms Paper7.NativeAKSRawFrame.ordinary
