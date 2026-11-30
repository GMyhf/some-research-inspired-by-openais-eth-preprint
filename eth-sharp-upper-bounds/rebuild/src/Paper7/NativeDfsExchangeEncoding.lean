import Paper7.NativeDfsExchangeReady
import Paper7.CircuitBlocksBoundaryPlainPlan
import Paper7.NativePhysicalStreamMap

/-! Insert and remove the controller's private framing at its boundary
with the original standard input and full returned word. -/
namespace Paper7.NativeDfsControl.Exchange.Encoding
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CounterCode.Stmt.Emitter NativeBinary NativePhysicalSlots.Stream Interpreter Flat
open CircuitLanguages.Preparation.Scratch.Map PermissionExposedPairStream

def n:Term 1:=.var 0
def scanLimit:Term 1:=n.plus (.constant 1)
def wrap:Plan 1:=.seq (literal [true,false]) (.seq (expand (fun b=>[true,b]) (interval (.constant 0) n)) (literal [false]))
def strip:Plan 1:=interval (.constant 2) (n.minus (.constant 3))
def source (b:Bool) (x:Bits):=record (b::x)

theorem lower (b:Bool) (x:Bits):source b x=[true,b]++(Scratch.Map.pairs x++[false]):=rfl
theorem length_ (b:Bool) (x:Bits):(source b x).length=2*x.length+3:=by
  rw [lower,List.length_append,List.length_append,pairs_size];simp;omega

theorem wrapped (x:Bits):
    let v:=fun _:Fin 1=>x.length
    text_ (scanLimit.eval v) (memory x) (n.eval v) wrap v=source false x:=by
  let v:=fun _:Fin 1=>x.length
  have interval_:=NativePhysicalSlots.Stream.interval_ (.constant 0) n (scanLimit.eval v) v (memory x) (n.eval v)
    (Nat.le_succ _) (by change 0+x.length≤x.length;omega)
  change text_ _ _ _ _ v=_;rw [wrap,text_,text_,literal_,expanded,interval_,literal_,show n.eval v=x.length from rfl]
  change [true,false]++((view (memory x) 0 x.length).flatMap (fun b=>[true,b])++[false])=_
  rw [memory_view];rfl

theorem unwrapped (f:Bool) (x:Bits):
    let input:=source f x;let v:=fun _:Fin 1=>input.length
    text_ (scanLimit.eval v) (memory input) (n.eval v) strip v=Scratch.Map.pairs x:=by
  let input:=source f x;let v:=fun _:Fin 1=>input.length;let m:=memory input
  have len:input.length=2*x.length+3:=length_ f x
  have n_:n.eval v=input.length:=rfl
  have room:2+(input.length-3)≤ input.length:=by omega
  have vis: view m 0 ([true,f]++(Scratch.Map.pairs x++[false])).length=([true,f]++(Scratch.Map.pairs x++[false])):=memory_view input
  obtain ⟨_,tail⟩:=view_split m 0 [true,f] (Scratch.Map.pairs x++[false]) vis
  have rest:view m 2 (Scratch.Map.pairs x++[false]).length=Scratch.Map.pairs x++[false]:=tail
  obtain ⟨actual,_⟩:=view_split m 2 (Scratch.Map.pairs x) [false] rest
  have l:(n.minus (.constant 3)).eval v=(Scratch.Map.pairs x).length:=by change input.length-3=_;rw [len,pairs_size];omega
  change text_ _ m _ strip v=_
  rw [strip,interval_ (.constant 2) (n.minus (.constant 3)) _ _ _ _ (by
    change input.length-3≤ input.length+1;omega) room,l];exact actual

theorem prep:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃C e:ℕ,PrintsWithin D o F (fun j=>C*(j+1)^e) ∧
    ∀x:Bits,F (Fields.word x)=Fields.word (source false x):=by
  obtain ⟨D,o,F,C,e,clock,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty wrap scanLimit n
  refine ⟨D,o,F,C,e,clock,?_⟩;intro x
  have h:=out (Fields.word x) (Nat.zero_lt_succ _)
  simp only [Fields.bits_word,Family.rows,rows] at h
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (h.trans (wrapped x)))

theorem export_:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃C e:ℕ,PrintsWithin D o F (fun j=>C*(j+1)^e) ∧
    ∀(b:Bool) (x:Bits),F (Fields.word (source b x))=Fields.word x:=by
  obtain ⟨D,o,F,C,e,clock,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty strip scanLimit n
  obtain ⟨R,r,A,a,filter⟩:=PermissionExposedPairFilter.physical
  obtain ⟨Q,q,fee⟩:=PermissionExposedPairFilter.compose_poly clock filter
  refine ⟨_,_,_,Q,q,fee,?_⟩;intro b x
  have h:=out (Fields.word (source b x)) (Nat.zero_lt_succ _)
  simp only [Fields.bits_word,Family.rows,rows] at h
  let ps:=x.map (fun b=>(true,b))
  have wire:raw ps=Scratch.Map.pairs x:=by simp only [ps,raw,List.flatMap_map,Scratch.Map.pairs]
  have word:F (Fields.word (source b x))=Fields.word (raw ps):=(Fields.word_bits _).symm.trans
    (congrArg Fields.word ((h.trans (unwrapped b x)).trans wire.symm))
  have picked:PermissionExposedPairStream.selected ps=x:=by
    change (x.map (fun b=>(true,b))).flatMap _=x
    rw [List.flatMap_map];exact List.flatMap_singleton' _
  change PermissionExposedPairFilter.result (F (Fields.word (source b x)))=_
  rw [word];exact (Fields.word_bits _).symm.trans (congrArg Fields.word ((PermissionExposedPairFilter.content ps).trans picked))
end Paper7.NativeDfsControl.Exchange.Encoding
#print axioms Paper7.NativeDfsControl.Exchange.Encoding.prep
#print axioms Paper7.NativeDfsControl.Exchange.Encoding.export_
