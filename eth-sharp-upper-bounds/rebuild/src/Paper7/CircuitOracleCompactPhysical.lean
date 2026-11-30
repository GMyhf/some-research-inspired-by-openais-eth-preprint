import Paper7.CircuitOracleCompactCanonical
import Paper7.CircuitLanguagePhysicalOutputs

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CompactWords Gates Counter.MarkScan ReductionLanguages Preparation

def length_ : Term 1:=.var 0
def marker:=warm scanner
def markOut:Fin marker.k:=Counter.port 13
def copier:=FamilyFile.transducer (family length_) (output length_)
def printedPort:Fin copier.k:=FamilyFile.output (family length_) (output length_)
def transducer:=Preparation.call marker markOut copier
def destination:Fin transducer.k:=Preparation.slot markOut printedPort

theorem copy (c : Circuit w):FamilyFile.original (family length_) (output length_) (Fields.word (markedFile c))=File.write (dense c):=by
  let y:=Fields.word (markedFile c)
  let v:Fin 1→ℕ:=fun _=>y.1
  have size_:length_.eval v=3*(entries c).length:=by change (markedFile c).length=_;rw [←Counter.MarkScan.packed,pack_size]
  have eq:=emitted c length_ v size_
  change FamilyFile.result (family length_) (output length_) v (Streaming.sym false (Fields.bits y))=_
  have source:Fields.bits y=pack (entries c):=by rw [show Fields.bits y=markedFile c from Fields.bits_word _,Counter.MarkScan.packed]
  rw [source];exact eq

theorem physical:∃K D : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c)
    ∃t≤K*(x.1+1)^D,let S:=run transducer.machine (transducer.initial x) t
      transducer.stopped S ∧ S.head destination=0 ∧ ∀z b,S.tape destination z b=RawWriter.sourceCell (Fields.word (File.write (dense c))) z b:=by
  obtain ⟨a,b,first⟩:=Counter.MarkScan.printed
  obtain ⟨e,d,second⟩:=FamilyFile.files (family length_) (output length_)
  let fee:=fun s : ℕ=>a*(s+1)^b+1+e*(3*s+1)^d
  have poly:PolyBound fee:=
    ((((PolyBound.constant a).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow b)).add (PolyBound.constant 1))).add
      ((PolyBound.constant e).mul ((((PolyBound.constant 3).mul PolyBound.identity).add (PolyBound.constant 1)).pow d))
  obtain ⟨K,D,cap⟩:=poly
  refine ⟨K,D,?_⟩
  intro w c
  let x:=Fields.word (File.write c)
  let y:=Fields.word (markedFile c)
  obtain ⟨t,ht,halt,home,bytes⟩:=first c
  obtain ⟨u,hu,stop,rear,file⟩:=second y
  have through:=Preparation.postcall marker copier markOut x y t u halt home bytes stop
  obtain ⟨s,hs,done,ports,_⟩:=through
  have size_:y.1=3*x.1:=full_size c
  change u≤e*(y.1+1)^d at hu
  rw [size_] at hu
  refine ⟨s,le_trans (hs.trans (Nat.add_le_add (Nat.add_le_add_right ht 1) hu)) (cap x.1),done,(ports printedPort).1.trans rear,?_⟩
  intro z j
  have wrote:=file z j
  change _=RawWriter.sourceCell (Fields.word (FamilyFile.original (family length_) (output length_) (Fields.word (markedFile c)))) z j at wrote
  rw [copy c] at wrote
  exact (congrFun (congrFun (ports printedPort).2 z) j).trans wrote

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.physical


