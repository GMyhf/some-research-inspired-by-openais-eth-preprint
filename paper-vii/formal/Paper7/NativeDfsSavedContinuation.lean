import Paper7.NativeDfsSavedCallback

/-! The request writer and resumed caller run on real standard bare
files. The unrestricted callee has its own time and space charges.
The caller file is physically saved and paired with the real reply. -/
namespace Paper7.NativeDfsControl.FileCall
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

def continuation (A:Decider) (a:Fin A.k) (D:Decider) (d:Fin D.k) (R:Decider):Decider:=
  let P:=call A a D;let out:=Preparation.slot a d
  call (PairMedia.pack P out) (PairMedia.port P out) R

def endPort (A:Decider) (a:Fin A.k) (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k):Fin (continuation A a D d R).k:=
  Preparation.slot (PairMedia.port (call A a D) (Preparation.slot a d)) r

theorem resumed (A:Decider) (a:Fin A.k) (D:Decider) (d:Fin D.k) (R:Decider) (r:Fin R.k)
    (x req ans y:Input) (p t z P W Z:ℕ) (pre:Returns A a x req p P) (external:Returns D d req ans t W)
    (after_:Returns R r (Fields.word (Counter.Tagged.pairWord (Fields.bits ans) (Fields.bits x))) y z Z):
    let cost:=PairMedia.fee ans.1 x.1
    ∃u≤3*x.1+5+p+t+z+cost+4,Returns (continuation A a D d R) (endPort A a D d R r) x y u
      (max (max (3*x.1+5) (max P W)+cost) Z):=by
  obtain ⟨u,le,first⟩:=executed A a D d x req ans p t P W pre external
  obtain ⟨s,ls,both⟩:=saved_pair (call A a D) (Preparation.slot a d) x ans u (max P W) first
  obtain ⟨h,lh,full⟩:=executed _ _ R r _ _ y s z _ Z both after_
  exact ⟨h,by omega,full⟩

end Paper7.NativeDfsControl.FileCall
#print axioms Paper7.NativeDfsControl.FileCall.resumed
