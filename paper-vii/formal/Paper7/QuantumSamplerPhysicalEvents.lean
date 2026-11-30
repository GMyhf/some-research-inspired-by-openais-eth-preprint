import Paper7.QuantumSamplerOrdinaryClock
import Paper7.QuantumFairPhysicalEpoch

/-! The actual ordinary packet transitions induce actual runs of the
fair machine. A decided branch costs no fair bit. An unresolved trial
consumes the next unread bit in the saved original packet. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Preparation.Scratch.Map QuantumFairPhysical
def Packet.body (p:Packet):=p.coinBit::p.isCoin::p.tail
abbrev PhysicalState (D:Decider) (o:Fin D.k):=QuantumFairPhysical.State (QuantumFairPhysical.Mode (Controller.device D o).q) (size_ D.k) 2
def Reached (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o) (p:Packet) (off:ℕ):Prop:=
  ∃v c,trace (fair D o) w root v=ready D o c false p.body off
def Emitted (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o) (word:List Bool) (off:ℕ):Prop:=
  ∃v,∀u,trace (fair D o) w root (v+u)=terminal D o word off
def FullyRuns (D:Decider) (o:Fin D.k):Prop:=
  ∀p:Packet,∃t W,FileCall.Returns D o (Fields.word p.file) (Fields.word p.out) t W
theorem reaches_next (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o) (p q:Packet)
    (off:ℕ) (run_:FullyRuns D o) (arr:Reached D o w root p off) (next:p.out=q.file):Reached D o w root q off:=by
  obtain ⟨v,c,hit⟩:=arr;obtain ⟨t,W,h⟩:=run_ p;rw [next] at h
  obtain ⟨s,_,d,_,back⟩:=QuantumFairPhysical.callback D o c off w p.body q.body false t W h
  exact ⟨v+s,d,by rw [split,hit];exact back⟩
theorem reaches_coin (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o) (p:Packet) (z:Live)
    (off:ℕ) (run_:FullyRuns D o) (arr:Reached D o w root p off) (asking:p.out=ask z.file):
    Reached D o w root (.coin (w off,z)) (off+1):=by
  obtain ⟨v,c,hit⟩:=arr;obtain ⟨t,W,h⟩:=run_ p;rw [asking] at h
  obtain ⟨s,_,_,back⟩:=asking_epoch D o c w p.body (true::z.file) off t W h
  exact ⟨v+s,fun _=>false,by rw [split,hit];exact back⟩
theorem reaches_end (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o) (p:Packet) (y:List Bool)
    (off:ℕ) (run_:FullyRuns D o) (arr:Reached D o w root p off) (done:p.out=true::true::y):
    Emitted D o w root y off:=by
  obtain ⟨v,c,hit⟩:=arr;obtain ⟨t,W,h⟩:=run_ p;rw [done] at h
  obtain ⟨s,_,_,_,stop⟩:=finished_epoch D o c w p.body y off t W h
  refine ⟨v+s,fun u=>?_⟩;rw [Nat.add_assoc,split,hit];exact stop u
#print axioms reaches_coin
#print axioms reaches_end
end Paper7.QuantumSamplingBranch
end
