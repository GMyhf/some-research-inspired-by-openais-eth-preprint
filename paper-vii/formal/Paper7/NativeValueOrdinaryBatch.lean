import Paper7.NativeValueBatchBits

/-! A polynomial ordinary decider for the queried language is executed
on every real request. The list is measured from its bytes, including
empty requests, and all answer bits are returned in their original order. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages WordSimulation.MultiTape
attribute [local irreducible] Prints Computes

theorem Capped.at_file {α:Type} {s f:α→Files.Word} {D:Decider} {o:Fin D.k} {K e:ℕ}
    (h:∀a,Decoder.At D o (Fields.word (s a)) (Fields.word (f a)) (K*((s a).length+1)^e)):
    Prints s f:=by
  have t:Prints s (fun a=>Capped.wordAt D o K e (Fields.word (s a))):=by
    simpa only [Function.comp_def,Fields.bits_word] using (Capped.all_inputs D o K e).reindex (fun a=>Fields.word (s a))
  exact t.congr (fun a=>(Capped.legal (h a)).trans (Fields.bits_word _))

theorem OrdinaryBatch.fits (q:Files.Word) (qs:List Files.Word) (h:q∈qs):
    q.length≤(Scratch.Map.records qs).length:=by
  induction qs with
  | nil=>simp at h
  | cons x xs ih=>
    change q.length≤(Scratch.Map.record x++Scratch.Map.records xs).length
    rw [List.length_append];rcases List.mem_cons.mp h with same|tail_
    · subst x;simp only [Scratch.Map.record,List.length_append,Scratch.Map.pairs_size,List.length_singleton];omega
    · exact (ih tail_).trans (Nat.le_add_left ..)

theorem OrdinaryBatch.records (A:Files.Word→Bool) (answers:Prints id (fun q=>[A q])):
    Prints Scratch.Map.records (fun qs=>qs.map A):=by
  obtain ⟨D,o,B,b,ok⟩:=GlobalParityModulusMenu.printed answers
  let R:=Preparation.call D o Decoder.Optional.bitMachine
  let T:=fun n=>B*(n+1)^b+2
  let cost:=fun n=>Scratch.Map.charge n (T n+3) 1
  have p:PolyBound (fun n=>n*cost n+3*n+2):=by
    dsimp only [cost,T,Scratch.Map.charge]
    repeat' first|exact PolyBound.identity|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow|apply PolyBound.constant
  obtain ⟨K,d,pay⟩:=p
  have enc:Prints Scratch.Map.records (fun qs=>Preparation.Batch.encoded (qs.map A)):=by
    apply Capped.at_file (D:=Preparation.Batch.driver R) (o:=Preparation.Batch.out R) (K:=K) (e:=d);intro qs
    let n:=(Scratch.Map.records qs).length
    have calls (q:Files.Word) (_:q∈qs):CountCompiler.Exhaust.Actual R (Fields.word q) (A q) (T q.length):=
      GlobalParityClockedVerifier.read_bit (ok q)
    have charges (q:Files.Word) (mem:q∈qs):Scratch.Map.charge q.length (T q.length+3) 1≤cost n:=by
      have l:q.length≤n:=fits q qs mem
      have pow_:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right l 1) b)
      dsimp only [cost,T,Scratch.Map.charge];omega
    obtain ⟨u,hu,state⟩:=CountCompiler.Sharp.answers R T A qs (cost n) calls charges
    have size:qs.length≤n:=(Relativized.Batch.query_cost qs).2
    have bound:=Nat.mul_le_mul_right (cost n) size
    have sum_:n*cost n+3*n+2≤K*(n+1)^d:=pay n
    exact ⟨u,by change u≤K*(n+1)^d;omega,state⟩
  exact enc.then_ (flatten.reindex (fun qs:List Files.Word=>qs.map A))

theorem OneRound.simulated {α:Type} {A:Files.Word→Bool} {src out:α→Files.Word}
    (h:OneRound A src out) (answers:Prints id (fun q=>[A q])):Prints src out:=by
  obtain ⟨calls,made,same⟩:=h
  exact (Capped.totalize made).then_ ((OrdinaryBatch.records A answers).reindex calls) |>.congr same

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.OneRound.simulated
