import Paper7.DegreeThreePlaneRealizationWires
import Paper7.DegreeThreePlaneOpenEnds

/-! Track each original base vertex and each non-signal base edge
through the actual chronological stages of the published drawing. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularPlacement
open PlaneCross Numeric OuterSkeleton Realization PhaseGeometry
open scoped Classical
variable {p:PlaneCross.Address.Input}
structure Preserved {t k:ℕ} {ps:List (Gate p)} {s:Growing.State (setup p) ps} {ids tail}
    (P:Presentation s.net) (S:State p t k s ids tail):Prop where
  names:∀v:Base.Vertex p.n p.m,∃w,P.view.v w=(Base.ids p.n p.m v).val ∧ S.pos w=.base v
  permanent:∀e:(setup p).E,(∀l,e≠(setup p).signal l)→ends s.net.G S.pos (s.ports e)=
    (.base ((setup p).G.src e),.base ((setup p).G.dst e))
theorem beginning (p:PlaneCross.Address.Input) (tail:Tail p):
    Preserved (base p.n p.m) (Realization.empty p tail):=⟨fun v=>⟨v,rfl,rfl⟩,fun _ _=>rfl⟩
theorem installed (ways:Connections p) (t:PlaneCross.Address.A p) (S:At p t.val) (h:Preserved (oldPres t) S):
    Preserved (nextPres t) (Realization.stage ways t S):=by
  constructor
  · intro v
    obtain ⟨u,at_,loc⟩:=h.names v
    have cap:(oldPres t).view.v u<(nextPres t).code.n:=by
      rw [Frame.next_size];exact ((oldPres t).view.v_lt u).trans_le (Nat.le_add_right ..)
    obtain ⟨w,hit⟩:=(nextPres t).full.vertices _ cap
    refine ⟨w,hit.trans at_,?_⟩
    change (frame p t).name (oldPres t) S.pos ((nextPres t).view.v w)=.base v
    rw [hit,Frame.old_name];exact loc
  · intro e fixed_
    change output (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos ((nextState t).ports e)=_
    rw [port_ends _ _ _ _ _ _ (nodup t),if_neg (fixed_ _),if_neg (fixed_ _)]
    exact h.permanent e fixed_
abbrev Kept (p:PlaneCross.Address.Input) (t:ℕ):=
  {S:At p t//Preserved (PlaneCross.Address.presented p (PlaneCross.Address.labels p t)) S}
def start (p:PlaneCross.Address.Input):Kept p 0:=by
  unfold Kept At
  have b:births p 0=[]:=by simp [births,PlaneCross.Address.old]
  rw [width_zero,PlaneCross.Address.labels_nil,b]
  exact ⟨Realization.empty p _,beginning p _⟩
def advance (ways:Connections p) (t:PlaneCross.Address.A p) (S:Kept p t.val):Kept p (t.val+1):=by
  unfold Kept At;rw [PlaneCross.Address.labels_succ,births_succ]
  exact ⟨Realization.stage ways t S.val,installed ways t S.val S.property⟩
def run (ways:Connections p) (t:ℕ) (room:t≤Compiler.count p):Kept p t:=by
  induction t with
  | zero=>exact start p
  | succ t ih=>exact advance ways ⟨t,room⟩ (ih (Nat.le_of_succ_le room))
structure Located {n m:ℕ} (T:ExactTable n m) where
  wires:Mesh.Corridor.Wires (Occurrence.crossed T).net.G (Step T) Site.temporary
  names:∀v:Base.Vertex n m,∃w,(Numeric.crossed T).view.v w=(Base.ids n m v).val ∧ wires.vertex w=.base v
  permanent:∀e:(Base.wired n m).E,(∀l,e≠(Base.wired n m).signal l)→
    ends (p:=⟨n,m,T⟩) (Occurrence.crossed T).net.G wires.vertex ((Occurrence.crossed T).ports e)=
      (.base ((Base.wired n m).G.src e),.base ((Base.wired n m).G.dst e))
def complete {n m:ℕ} (T:ExactTable n m) (live:T.Live):Located T:=by
  let p:PlaneCross.Address.Input:=⟨n,m,T⟩
  let ways:=Paths.original p
  have S:=run ways (Compiler.count p) le_rfl
  unfold Kept At at S
  rw [width_end,PlaneCross.Address.labels_end] at S
  have end_:Compiler.count p=3*p.m:=Nat.mul_comm ..
  rw [end_] at S
  exact ⟨S.val.wires live ways.at_end,S.property.names,S.property.permanent⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularPlacement
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularPlacement.complete
