import Paper7.CircuitBlocksLocalStandardFile
import Paper7.CircuitBlocksFamilyInputRun

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Placement.Shared

structure CountDevice where
  q:ℕ
  k:ℕ
  B:ℕ
  machine:Machine q k B
  boot:List Bool→Config q k B
  port:Fin k
  bit:Fin B
  home:∀xs i,(boot xs).head i=0

def CountDevice.Returned (P:CountDevice) (xs:List Bool) (t width:ℕ) (ys:List Bool):Prop:=
  let M:=P.machine;let J:=P.boot xs;let R:=run M J t
  Walsh.Replay.Contained M J t width ∧ M.table.get (code (read R))=none ∧ R.head P.port=0 ∧ ∀z,R.tape P.port z P.bit=memory ys z

theorem raw_bit (xs:List Bool) (z:ℤ):Relativized.RawWriter.sourceCell (Fields.word xs) z 0=memory xs z:=by
  by_cases neg:z<0
  · simp [Relativized.RawWriter.sourceCell,memory,Streaming.sym,neg]
  · by_cases inside:z.toNat<xs.length
    · simp [Relativized.RawWriter.sourceCell,Fields.word,memory,Streaming.sym,neg,inside]
    · simp [Relativized.RawWriter.sourceCell,Fields.word,memory,Streaming.sym,neg,inside]

def device (F:Family 2) (D:Decider) (a:Fin D.k):CountDevice where
  q:=_
  k:=_
  B:=_
  machine:=EntryExtract.joint (Relay.Chain.output F D.k) 0 (Relay.Chain.machine F D.machine a)
  boot xs:=EntryExtract.begin_ (Relay.Chain.output F D.k) 0 (Relay.Chain.boot F a (D.initial (Fields.word xs)))
  port:=(receiver 3 (Relay.Loader.budget F.recordPrinter.scratch+3+D.k)).slot 2
  bit:=(receiver 2 8).slot 0
  home xs j:=EntryExtract.zero_heads (Relay.Chain.output F D.k) (0:Fin 8) (Relay.Chain.boot F a (D.initial (Fields.word xs))) (by
    intro k;change ((Relay.Chain.send F a).lookup k).elim 0 (D.initial (Fields.word xs)).head=0
    cases (Relay.Chain.send F a).lookup k <;>rfl) j

theorem returned (F:Family 2) (D:Decider) (a:Fin D.k) (xs:List Bool) (t s:ℕ) (ys:List Bool)
    (val:EntryExtract.File (Relay.Chain.output F D.k) 0 (Relay.Chain.machine F D.machine a)
      (Relay.Chain.boot F a (D.initial (Fields.word xs))) t s ys):(device F D a).Returned xs t s ys:=by
  obtain ⟨space,stop,pos,bits⟩:=val
  exact ⟨space,stop,pos,fun z=>(bits z 0).trans (raw_bit ys z)⟩

theorem amount_fits (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):
    amount O p j o Y<2^(w+1):=by
  let h:=hidden O p j
  have from_:=congrArg Int.toNat (entry_count O p j o Y)
  have eq:tally O p j o Y (2^h)=amount O p j o Y:=from_
  have hi:h≤w:=Ordinal.bound _ _
  rw [←eq];exact (tally_le O p j o Y _).trans_lt ((Nat.pow_le_pow_right (by decide) hi).trans_lt (Nat.pow_lt_pow_succ (by decide : 1<2)))

theorem count_device:∃D:Decider,∃a:Fin D.k,∃C e:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g)
    (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),b≤w+g→
    let S:=(Code.write (GateQueries.circuit p o)).length;let W:=C*(S+w+interfaces O p+1)^e
    ∃t,t≤2^hidden O p j*W ∧ (device engine2 D a).Returned (bareQuery O p j o Y) t W (BitStream.low (w+1) (amount O p j o Y) []):=by
  obtain ⟨D,a,C,e,run_⟩:=standard_entry
  refine ⟨D,a,C,e,?_⟩;intro w g b O p j o Y labels;obtain ⟨t,h,val⟩:=run_ O p j o Y labels
  exact ⟨t,h,returned engine2 D a _ _ _ _ val⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.count_device

