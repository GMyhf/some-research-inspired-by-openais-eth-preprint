import Paper7.NativeDfsTokenFile
import Paper7.NativePhysicalDimHeader
import Paper7.NativeGraphRawFrame

/-! Strip only the two output coordinate indices and the public
prefix marker. Every true packet parameter and every payload bit is
re-encoded in the precise eight-track bare evaluator grammar. -/
noncomputable section
namespace Paper7.NativeDfsPacket.Transpose
open NativeDfsTokenScan NativePhysicalSlots.File NativeBoolean.ParameterStream NativeGraphFrame
open WordSimulation.MultiTape Streaming CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def project:RawFamily.Token 20→List (RawFamily.Token 17)
  | .parameter i=>if h:i.val<17 then [.parameter ⟨i.val,h⟩] else []
  | .payload b=>[.payload b]
  | .end_=>[.end_]
def send (t:Option (RawFamily.Token 20)):List Bool:=(t.elim [] project).flatMap (bytes (by decide))

theorem header_same (v:Fin 17→ℕ) (a b:ℕ) (ha:a≤17) (hb:b≤17) (eq_:a=b):
    RawFamily.header v a ha=RawFamily.header v b hb:=by subst b;rfl

theorem header (v:Fin 17→ℕ) (q i n:ℕ) (hn:n≤19):
    let old:=extend (NativePacketThreshold.values v q i) 0
    (RawFamily.header old n (by omega)).flatMap project=RawFamily.header v (min n 17) (by omega):=by
  let old:=extend (NativePacketThreshold.values v q i) 0
  dsimp only
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [RawFamily.header,List.flatMap_append,ih (Nat.le_of_succ_le hn)]
    by_cases lt:n<17
    · rw [header_same v _ n _ lt.le (Nat.min_eq_left lt.le),header_same v _ (n+1) _ lt (Nat.min_eq_left lt),List.flatMap_replicate]
      rw [show RawFamily.header v (n+1) lt=RawFamily.header v n lt.le++List.replicate (v ⟨n,lt⟩) (.parameter ⟨n,lt⟩) from rfl]
      let j:Fin 17:=⟨n,lt⟩
      have one:project (RawFamily.Token.parameter (⟨n,by omega⟩:Fin 20))=[.parameter j]:=dif_pos lt
      have val:old (⟨n,by omega⟩:Fin 20)=v j:=by
        change extend (NativePacketThreshold.values v q i) 0 (Fin.castAdd 2 j).castSucc=v j
        rw [extend,Fin.lastCases_castSucc,NativePacketThreshold.values,Fin.append_left]
      rw [one,show (extend (NativePacketThreshold.values v q i) 0) (⟨n,by omega⟩:Fin 20)=v j from val];simp [j]
    · have high:17≤n:=Nat.le_of_not_gt lt
      rw [header_same v _ 17 _ le_rfl (Nat.min_eq_right high),header_same v _ 17 _ le_rfl (Nat.min_eq_right (by omega)),List.flatMap_replicate]
      have none_:project (.parameter (⟨n,by omega⟩:Fin 20))=[]:=dif_neg lt
      rw [none_];simp

theorem source (v:Fin 17→ℕ) (q i:ℕ) (pre:List Bool):
    (sourceFile (NativePacketThreshold.values v q i) pre).flatMap project=RawFamily.file v pre:=by
  have head_:=header v q i 19 le_rfl
  have payload:(pre.map RawFamily.Token.payload).flatMap project=pre.map RawFamily.Token.payload:=by
    induction pre with
    | nil=>rfl
    | cons b bs h=>simp only [List.map_cons,List.flatMap_cons,project,h,List.singleton_append]
  have marker:project (.parameter (Fin.last 19))=[]:=rfl
  have end_:project .end_=[.end_]:=rfl
  change (RawFamily.header (extend (NativePacketThreshold.values v q i) 0) 19 _).flatMap project=RawFamily.header v 17 le_rfl at head_
  simp only [sourceFile,List.flatMap_append,head_,List.flatMap_singleton,payload,marker,end_,RawFamily.file,List.append_nil]

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀(v:Fin 17→ℕ) (q i:ℕ) (pre:List Bool),f (binarySource (by decide:19≤123) (NativePacketThreshold.values v q i) pre)=
      RawFamily.binarySource (by decide:17≤252) v pre:=by
  let A:=alphabet (by decide:20≤124)
  obtain ⟨D,o,f,C,e,prep,converted⟩:=NativeDfsTokenScan.ordinary A (by decide) send
  refine ⟨D,o,f,C,e,prep,?_⟩;intro v q i pre
  let ts:=sourceFile (NativePacketThreshold.values v q i) pre
  have before:Fields.bits (binarySource (by decide:19≤123) (NativePacketThreshold.values v q i) pre)=(ts.map some).flatMap (spell A):=by
    rw [binarySource,token_bits,List.flatMap_map];rfl
  have after_:(ts.map some).flatMap send=Fields.bits (RawFamily.binarySource (by decide:17≤252) v pre):=by
    rw [RawFamily.binarySource,exact_bytes,List.flatMap_map,←source v q i pre,List.flatMap_assoc];rfl
  exact (congrArg f ((Fields.word_bits _).symm.trans (congrArg Fields.word before))).trans
    ((converted _).trans ((congrArg Fields.word after_).trans (Fields.word_bits _)))

end Paper7.NativeDfsPacket.Transpose
#print axioms Paper7.NativeDfsPacket.Transpose.ordinary
