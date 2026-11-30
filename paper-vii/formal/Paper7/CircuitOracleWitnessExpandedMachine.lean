import Paper7.CircuitOracleWitnessRowPrinter
import Paper7.CircuitLanguagePhysicalOutputs
import Paper7.CircuitOracleWitnessSource

namespace Paper7.CircuitLanguages.Relativized.WitnessPlan
open Gates WordSimulation.MultiTape CounterCode.Stmt.Emitter ReductionLanguages Preparation

def actualLength : Term 1:=.var 0
def generator:=FamilyFile.transducer (family actualLength) (output actualLength)
def filePort:Fin generator.k:=FamilyFile.output (family actualLength) (output actualLength)
def expanded:=Preparation.call WitnessSource.joined WitnessSource.out generator
def destination:Fin expanded.k:=Preparation.slot WitnessSource.out filePort

theorem source_file (c : Circuit w):FamilyFile.original (family actualLength) (output actualLength) (Fields.word (WitnessSource.file c))=
    File.write (WitnessSearch.restricted c (fun _=>none)):=by
  let v:Fin 1→ℕ:=fun _=>(WitnessSource.file c).length
  change FamilyFile.result (family actualLength) (output actualLength) v (Streaming.sym false (Fields.bits (Fields.word (WitnessSource.file c))))=_
  rw [Fields.bits_word,WitnessSource.memory]
  exact writes c actualLength v (WitnessSource.size c)

set_option maxHeartbeats 4000000 in
theorem physical:∃K D : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c)
    ∃t≤K*(x.1+w+1)^D,let S:=run expanded.machine (expanded.initial x) t
      expanded.stopped S ∧ S.head destination=0 ∧ S.tape destination=RawWriter.sourceCell (Fields.word (File.write (WitnessSearch.restricted c (fun _=>none)))):=by
  obtain ⟨a,b,first⟩:=WitnessSource.printed
  obtain ⟨e,d,second⟩:=FamilyFile.files (family actualLength) (output actualLength)
  let fee:=fun n : ℕ=>a*(n+1)^b+1+e*(3*n+2)^d
  have poly:PolyBound fee:=by
    unfold fee
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,D,cap⟩:=poly
  refine ⟨K,D,?_⟩;intro w c
  let x:=Fields.word (File.write c)
  let y:=Fields.word (WitnessSource.file c)
  obtain ⟨t,ht,halt,home,bytes⟩:=first c
  obtain ⟨u,hu,stop,rear,file⟩:=second y
  obtain ⟨s,hs,done,ports,_⟩:=Preparation.postcall WitnessSource.joined generator WitnessSource.out x y t u halt home
    (fun z j=>congrFun (congrFun bytes z) j) stop
  have size_:y.1=3*x.1+w+1:=WitnessSource.size c
  have upper:u≤e*(3*(x.1+w)+2)^d:=hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [size_];omega) d))
  have fee_:s≤fee (x.1+w):=by dsimp only [fee];change t≤a*(x.1+w+1)^b at ht;omega
  refine ⟨s,fee_.trans (cap _),done,(ports filePort).1.trans rear,?_⟩
  funext z j
  have wrote:=file z j
  change _=RawWriter.sourceCell (Fields.word (FamilyFile.original (family actualLength) (output actualLength) (Fields.word (WitnessSource.file c)))) z j at wrote
  rw [source_file c] at wrote
  exact (congrFun (congrFun (ports filePort).2 z) j).trans wrote

end Paper7.CircuitLanguages.Relativized.WitnessPlan
#print axioms Paper7.CircuitLanguages.Relativized.WitnessPlan.physical
