import Paper7.QuantumSurdBitProgram
import Paper7.NativeBinaryPrefixMemory

/-! This fixed ordinary binary transducer receives two actual signed
words at the public measured precision and returns exactly one bit.
Its full read, scratch, and return costs are charged to the raw file. -/
namespace Paper7.QuantumComparison
open QuantumSurd FinitePrecision NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def heightT:Term 1:=.var 0
def key (b:Bool):Term 1:=if b then width heightT else .constant 0
def destination:Term 1:=(width heightT).plus (width heightT)
def inputs (h:ℕ) (p:Pair):List Bool:=
  let w:=magnitude h+1;encode w (p.a:Word w)++encode w (p.b:Word w)
theorem values (h:ℕ) (p:Pair) (b:Bool):
    view (memory (inputs h p)) ((key b).eval ![h]) ((width heightT).eval ![h])=
      encode (magnitude h+1) (data_ p b:Word (magnitude h+1)):=by
  let w:=magnitude h+1;let A:=encode w (p.a:Word w);let B:=encode w (p.b:Word w)
  have sizeA:A.length=w:=encode_length _;have sizeB:B.length=w:=encode_length _
  cases b
  · change view (memory (A++B)) 0 w=A
    rw [←sizeA];apply Eq.trans _ (memory_view A)
    simp only [view_ofFn,List.ofFn_inj];funext i;exact prefix_memory A B _ (by simp)
  · change view (memory (A++B)) w w=B
    have shift:=suffix_view A B 0 w
    rw [sizeA,Nat.add_zero] at shift;rw [shift,←sizeB,memory_view]
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀h:ℕ,∀p:Pair,p.a.natAbs≤2^h→p.b.natAbs≤2^h→
      Fields.bits (f (RawFamily.binarySource (by decide:1≤252) ![h] (inputs h p)))=[QuantumSurd.nonneg p]:=by
  obtain ⟨D,o,f,C,e,cost,run_⟩:=PermissionExposedSliceFile.ordinary (machine heightT key destination) (by decide)
    (slot heightT key destination) (.constant 1)
  refine ⟨D,o,f,C,e,cost,?_⟩;intro h p a b
  have fit (q:Bool):(key q).eval ![h]+(width heightT).eval ![h]≤destination.eval ![h]:=by
    cases q with
    | false=>change 0+(magnitude h+1)≤(magnitude h+1)+(magnitude h+1);omega
    | true=>exact le_rfl
  have real_:=computed heightT key destination ![h] (memory (inputs h p)) p a b fit (values h p)
  rw [run_];change view _ _ 1=_
  rw [view_ofFn,List.ofFn_succ,List.ofFn_zero];simpa using real_
#print axioms ordinary
end Paper7.QuantumComparison
