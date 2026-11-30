import Paper7.NativeDfsReplayRequest

namespace Paper7.NativeDfsReplayExport.Request
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitBlocks CircuitBlocks.Boundary.BlockEntry CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream QuadraticVerifier.RankReduction.Physical

def framed (pre:List Bool) (L:Term k):Plan k:=.seq (tag (base k) .dimension) (.seq (tag (number k) .rank)
  (.seq (literal (Relay.binary (pre.map .data))) (expand (fun b=>Relay.bits (.data b)) (interval (.constant 0) L))))

theorem framed_bytes (pre:List Bool) (L:Term k) (v:Fin k→ℕ) (xs:List Bool) (len:xs.length=L.eval v):
    text_ ((limit L).eval v) (memory xs) (L.eval v) (framed pre L) v=
      Relay.binary (request ((base k).eval v) ((number k).eval v) (pre++xs)):=by
  let U:=(limit L).eval v;let h:=L.eval v
  have bounds:U=(base k).eval v+((number k).eval v+(h+1)):=rfl
  have one:=tag_ (base k) .dimension U (memory xs) h v (by omega)
  have two:=tag_ (number k) .rank U (memory xs) h v (by omega)
  have payload:=interval_ (.constant 0) L U v (memory xs) h (by change h≤U;omega) (by change 0+h≤h;omega)
  change text_ U (memory xs) h (interval (.constant 0) L) v=view (memory xs) 0 h at payload
  have bytes:view (memory xs) 0 h=xs:=by rw [show h=xs.length from len.symm];exact memory_view xs
  change text_ U _ h (framed pre L) v=_
  rw [framed,text_,text_,text_,one,two,literal_,expanded,payload,bytes]
  simp only [Relay.binary,request,List.flatMap_append,List.flatMap_map,List.map_append]

theorem framed_printed (hk:k≤252) (pre:List Bool) (L:Term k):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun z=>C*(z+1)^e) ∧
    ∀(v:Fin k→ℕ) (xs:List Bool),xs.length=L.eval v→
      f (RawFamily.binarySource hk v xs)=Fields.word (Relay.binary (request ((base k).eval v) ((number k).eval v) (pre++xs))):=by
  obtain ⟨D,o,f,C,e,prep,bytes⟩:=NativePhysicalSlots.Stream.physical hk .empty (framed pre L) (limit L) L
  refine ⟨D,o,f,C,e,prep,?_⟩;intro v xs len
  have pos:0<(limit L).eval v:=by change 0<(base k).eval v+((number k).eval v+(L.eval v+1));omega
  have file:=bytes v xs pos
  change Fields.bits (f (RawFamily.binarySource hk v xs))=text_ _ (memory xs) _ _ _ at file
  rw [framed_bytes pre L v xs len] at file
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word file)

end Paper7.NativeDfsReplayExport.Request
#print axioms Paper7.NativeDfsReplayExport.Request.framed_printed
