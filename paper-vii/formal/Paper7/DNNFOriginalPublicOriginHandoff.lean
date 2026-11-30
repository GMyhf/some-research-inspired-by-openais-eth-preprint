import Paper7.DNNFOriginalPublicOriginPorts

/-! Only the seven shared low tracks pass between the source parser and
the row machine. The eighth scanner track is private. The receiver owns
the unary track and the single marked origin used for its matrix rewind. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
open OrdinarySource WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeArithmeticFile Placement

def targetSize (F : Family 3):=Handoff.Layout.lanes Handoff.sourceSize (Handoff.targetSize F)
def sendT (F : Family 3):=Shared.sender ports (Handoff.adapterLayout F)
def recvT (F : Family 3):=Shared.receiver (targetSize F) 11
def sendB:=Shared.sender oldTracks newTracks
def recvB:=Shared.receiver 9 8

def signal (F : Family 3) (i : Fin (targetSize F+11)) (z : ℤ) (j : Fin (9+8)):=
  decide (i=(recvT F).slot ((Handoff.adapterLayout F).slot 4) ∧ z=0 ∧ j=recvB.slot 8)
def ambient (F : Family 3) (q : ℕ) (marked : Bool) : Config q (targetSize F+11) (9+8):=
  ⟨fun _=>false,fun _=>0,fun i z j=>marked && signal F i z j⟩
def load (F : Family 3) (marked : Bool) (C : Config q 11 8):=Placement.fill (sendT F) sendB (ambient F q marked) C
def launch (F : Family 3):=(Handoff.Measured.boot F (dims 0 0) [] []).register

theorem slots_equal (p : Placement.Layout a b) {i j : Fin a} : p.slot i=p.slot j ↔ i=j:=by
  constructor
  · intro h;have v:=congrArg p.lookup h;rw [p.lookup_slot,p.lookup_slot] at v;exact Option.some.inj v
  · rintro rfl;rfl

theorem mark_at (F : Family 3) (i : Fin (targetSize F)) (z : ℤ) (j : Fin 9):
    signal F ((recvT F).slot i) z (recvB.slot j)=decide (i=(Handoff.adapterLayout F).slot 4 ∧ z=0 ∧ j=8):=by
  simp only [signal,slots_equal]

theorem boot_head (F : Family 3) (xs : List Bool) (w : ℕ) (i : Fin (targetSize F)) :
    (Handoff.Measured.boot F (dims xs.length w) xs []).head i=((Handoff.adapterLayout F).lookup i).elim 0 (wanted xs w).head:=rfl

theorem boot_cell (F : Family 3) (xs : List Bool) (w : ℕ) (i : Fin (targetSize F)) (z : ℤ) (j : Fin 9) :
    (Handoff.Measured.boot F (dims xs.length w) xs []).tape i z j=((Handoff.adapterLayout F).lookup i).elim false
      (fun k=>(wanted xs w).tape k z j):=by
  cases e:(Handoff.adapterLayout F).lookup i <;>
    simp only [Handoff.Measured.boot,Sequential.leftState,Handoff.Measured.housed,Placement.fill,e,Handoff.all9,
      Placement.Layout.refl,Option.elim_none,Option.elim_some] <;> rfl

theorem handed (F : Family 3) (xs : List Bool) (w : ℕ) (C : Config q 11 8)
    (heads : ∀k,C.head (ports.slot k)=(wanted xs w).head k)
    (cells : ∀k z j,C.tape (ports.slot k) z (oldTracks.slot j)=(wanted xs w).tape k z (newTracks.slot j)) :
    Placement.restrict (recvT F) recvB (Sequential.transfer (launch F) (load F true C))=
      Handoff.Measured.boot F (dims xs.length w) xs []:=by
  let u:=Handoff.adapterLayout F
  let large:=ambient F q true
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change (Shared.view ports u oldTracks newTracks (launch F) large C).head i=(Handoff.Measured.boot F (dims xs.length w) xs []).head i
    rw [Shared.head,boot_head]
    cases hit:u.lookup i with
    | none=>rfl
    | some k=>exact heads k
  · funext i z j
    change (Shared.view ports u oldTracks newTracks (launch F) large C).tape i z j=(Handoff.Measured.boot F (dims xs.length w) xs []).tape i z j
    rw [Shared.cell,boot_cell]
    change _=(u.lookup i).elim false (fun k=>(wanted xs w).tape k z j)
    have under : large.tape ((recvT F).slot i) z (recvB.slot j)=decide (i=u.slot 4 ∧ z=0 ∧ j=8):=mark_at F i z j
    cases hit:u.lookup i with
    | none=>
      have ne : i≠u.slot 4:=by intro eq;rw [eq,u.lookup_slot] at hit;contradiction
      simpa only [ne,false_and,decide_false] using under
    | some k=>
      have pos:=u.slot_lookup i k hit
      cases high:newTracks.lookup j with
      | none=>
        change large.tape ((recvT F).slot i) z (recvB.slot j)=(wanted xs w).tape k z j
        rw [wants_high xs w k z j high]
        have eq_ : i=u.slot 4 ↔ k=4:=by rw [←pos];exact slots_equal u
        simpa only [eq_] using under
      | some l=>
        have p:=newTracks.slot_lookup j l high
        simpa only [←p] using cells k z l

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution.handed
