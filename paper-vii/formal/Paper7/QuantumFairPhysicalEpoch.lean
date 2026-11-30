import Paper7.QuantumFairPhysicalBounds

/-! A complete physical feedback epoch starts on the resident ordinary
file. A request writes precisely the next unused stream bit. A settled
output stops at the origin. Space is bounded by the callback workspace
and the six local head movements, independently of its running time. -/
namespace Paper7.QuantumFairPhysical
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Preparation.Scratch.Map
open NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller

def terminal (D:Decider) (o:Fin D.k) (x:List Bool) (off:ℕ):State (Mode (Controller.device D o).q) (size_ D.k) 2:=
  placed (slot D.k 0) (.inr .done_) 0 (filePair (Controller.source true (true::x)) []) off

theorem home (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool)
    (status:Bool) (x:List Bool) (off:ℕ) (i:Fin (size_ D.k)):(ready D o c status x off).head i=0:=by
  simp [ready,placed]

theorem asking_epoch (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool)
    (w:ℕ→Bool) (x y:List Bool) (off T W:ℕ)
    (ok:FileCall.Returns D o (Fields.word (false::x)) (Fields.word (true::false::y)) T W):
    ∃u≤fee x (false::y) T+6,
      stays (fair D o) w (ready D o c false x off) u (max (room x (false::y) W) 6) ∧
      trace (fair D o) w (ready D o c false x off) u=ready D o (fun _=>false) false (w off::y) (off+1):=by
  obtain ⟨v,hv,d,within,arrived⟩:=callback D o c off w x (false::y) true T W ok
  let old:=ready D o c false x off;let mid:=ready D o d true (false::y) off
  have small:=zero_stays (fair D o) w mid 6 (fun i=>home D o _ _ _ _ i)
  exact ⟨v+6,by omega,joined (fair D o) w old mid v 6 _ _ arrived within small,by rw [split,arrived];exact one_coin ..⟩

theorem finished_epoch (D:Decider) (o:Fin D.k) (c:Fin (FixedOrigin.binary D o).q→Bool)
    (w:ℕ→Bool) (x y:List Bool) (off T W:ℕ)
    (ok:FileCall.Returns D o (Fields.word (false::x)) (Fields.word (true::true::y)) T W):
    ∃u≤fee x (true::y) T+6,
      stays (fair D o) w (ready D o c false x off) u (max (room x (true::y) W) 6) ∧
      trace (fair D o) w (ready D o c false x off) u=terminal D o y off ∧
      ∀h,trace (fair D o) w (ready D o c false x off) (u+h)=terminal D o y off:=by
  obtain ⟨v,hv,d,within,arrived⟩:=callback D o c off w x (true::y) true T W ok
  let old:=ready D o c false x off;let mid:=ready D o d true (true::y) off
  have small:=zero_stays (fair D o) w mid 6 (fun i=>home D o _ _ _ _ i)
  have end_:trace (fair D o) w old (v+6)=terminal D o y off:=by rw [split,arrived];exact last_ ..
  refine ⟨v+6,by omega,joined (fair D o) w old mid v 6 _ _ arrived within small,end_,?_⟩
  intro h;rw [split,end_];exact frozen _ _ _ rfl _
#print axioms asking_epoch
#print axioms finished_epoch
end Paper7.QuantumFairPhysical
