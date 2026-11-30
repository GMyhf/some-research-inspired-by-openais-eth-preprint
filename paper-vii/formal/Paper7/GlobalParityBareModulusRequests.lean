import Paper7.GlobalParityBareModulusData
import Paper7.GlobalParityParameterFrame

/-! From the undressed input and its flat fair bits, produce the actual
seven-track padded host input, then the four ordinary permission queries.
The same physically selected polynomial supplies every request. -/
namespace Paper7.GlobalParityBareModulusRequests
open GlobalParityBareModulusData GlobalParityModulusRequest GlobalParityModulusCoins
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open NativeDfsControl.Files NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap

def field (t : Tape c e) : Row (n t+1) := (GlobalParitySelectedFour.pick (words t)).getD (zeroWord _)

def trial (i : Fin 4) (t : Tape c e) : Job := ⟨t.x,n t,field t,samples t i⟩

theorem field_file (c e : ℕ) : Prints (@bare c e) (fun t=>RawTape.bits (field t)) := by
  let w:=fun t:Tape c e=>tally (n t+1)
  have zeros : Prints (@bare c e) (fun t=>List.replicate (n t+1) false) :=
    ((measured c e).successor.then_ (substitute w (fun _=>[false]))).congr
      (fun t=>by rw [←List.map_eq_flatMap,List.map_const'];simp [w,tally])
  apply ((selected_file c e).ifEmpty zeros (selected_file c e)).congr
  intro t;unfold modulusWord field
  cases GlobalParitySelectedFour.pick (words t) <;> simp [RawTape.bits_length,RawTape.zero_bits]

theorem public_file (c e : ℕ) (i:Fin 4) : Prints (@bare c e) (fun t=>publicWord (trial i t)) :=
  (((field_file c e).append (component_file c e false i)).append (component_file c e true i)).append (original_file c e)

theorem parameter_file {T:Type} (s:T→Word) (ns:T→Fin 3→ℕ)
    (fields:∀i,Prints s (fun t=>tally (ns t i))) (j:ℕ) (h:j≤3) :
    Prints s (fun t=>(RawFamily.header (extend (ns t) 0) j (by omega)).flatMap GlobalParityParameterFrame.spelling) := by
  induction j with
  | zero => exact constant s []
  | succ j ih =>
    let i:Fin 3:=⟨j,h⟩
    let token:RawFamily.Token 4:=.parameter i.castSucc
    have last_ : Prints s (fun t=>(List.replicate (ns t i) token).flatMap GlobalParityParameterFrame.spelling) :=
      ((fields i).then_ (substitute _ (fun _=>GlobalParityParameterFrame.spelling token))).congr
        (fun t=>by simpa only [tally,List.length_replicate] using
          GlobalParityParameterFrame.replicated (tally (ns t i)) token GlobalParityParameterFrame.spelling)
    apply ((ih (by omega)).append last_).congr;intro t
    rw [RawFamily.header,List.flatMap_append]
    have v:(extend (ns t) 0) (⟨j,by omega⟩ : Fin 4)=ns t i := by
      change (extend (ns t) 0) i.castSucc=ns t i; exact Fin.lastCases_castSucc .. 
    rw [v];rfl

theorem encoded (c e:ℕ) (i:Fin 4) : Prints (@bare c e) (fun t=>Fields.bits (source (trial i t))) := by
  let ns:=fun t:Tape c e=>GlobalParityModulusVerifier.env (n t) t.x.1
  let q:=fun t:Tape c e=>publicWord (trial i t)
  let src:=@bare c e;let spell:=GlobalParityParameterFrame.spelling
  have fields (j:Fin 3) : Prints src (fun t=>tally (ns t j)) := by
    fin_cases j
    · exact (measured c e).successor
    · exact (original_file c e).length_.congr (fun t=>congrArg tally List.length_ofFn)
    · exact measured c e
  have h:=parameter_file src ns fields 3 le_rfl
  have b:Prints src (fun t=>(q t).flatMap (fun x=>spell (.payload x))) :=
    (public_file c e i).then_ (substitute q (fun x=>spell (.payload x)))
  have sep:=constant src (spell (.parameter (Fin.last 3)))
  have last_:=constant src (spell .end_)
  apply (((h.append sep).append b).append last_).congr;intro t
  rw [GlobalParityModulusRequest.source,NativeBoolean.ParameterStream.binarySource,GlobalParityParameterFrame.token_bits]
  simp only [NativeBoolean.ParameterStream.sourceFile,List.flatMap_append,List.flatMap_singleton,List.flatMap_map]
  rfl

theorem toComputed {T:Type} {s:T→Word} {f:T→Input} (p:Prints s (fun t=>Fields.bits (f t))) :
    Computed (fun t=>Fields.word (s t)) f := by
  obtain ⟨D,o,g,C,d,clock,printed⟩:=p
  exact from_total _ _ D o g C d clock (fun t=>(printed t).trans (Fields.word_bits _))

theorem requested (V:Verifier) (c e:ℕ) : ∃q:Fin 4→Tape c e→Input,
    (∀i,Computed (fun t=>Fields.word (bare t)) (q i)) ∧
    ∀i t,GlobalParityWholeRequest.Answers (q i t) (GlobalParityModulusSamples.parity (field t)
      (GlobalParityOrdinary.S V t.x (n t)) (samples t i)).val := by
  obtain ⟨f,⟨D,o,C,d,prog⟩,answers⟩:=GlobalParityModulusRequest.requested V
  exact ⟨fun i t=>f (trial i t),fun i=>PermissionFixedPhysicalMap.compose (toComputed (encoded c e i))
    ⟨D,o,C,d,fun t=>prog (trial i t)⟩,fun i t=>answers (trial i t)⟩

#print axioms requested
end Paper7.GlobalParityBareModulusRequests
