import Paper7.DegreeThreePlaneRealizationPieces
import Paper7.DegreeThreePlanePhaseRails

/-! The integer edge names of the new provisional ports and tracks
identify exactly which cuts and which final ladder rows are still open. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross Numeric OuterSkeleton PhaseGeometry
open scoped Classical
variable {p:PlaneCross.Address.Input}
abbrev oldState (t:PlaneCross.Address.A p):=PlaneCross.Address.state p (PlaneCross.Address.labels p t.val)
abbrev oldPres (t:PlaneCross.Address.A p):=PlaneCross.Address.presented p (PlaneCross.Address.labels p t.val)
abbrev item (t:PlaneCross.Address.A p):=Occurrence.item p.T (PlaneCross.Address.order p t)
abbrev meetings (t:PlaneCross.Address.A p):=PlaneCross.Address.typedCrossings p t
abbrev nextState (t:PlaneCross.Address.A p):=Growing.add (oldState t) (item t) (meetings t)
abbrev nextPres (t:PlaneCross.Address.A p):=Phase.next (oldState t) (oldPres t) (item t) (meetings t)
abbrev At (p:PlaneCross.Address.Input) (t:ℕ):=State p t (width p t) (PlaneCross.Address.state p (PlaneCross.Address.labels p t)) (births p t) (tail p (width p t))
theorem nodup (t:PlaneCross.Address.A p):(meetings t).Nodup:=Schedule.unique_ ..
def varEdge (p:PlaneCross.Address.Input) (v:Fin p.n): (setup p).E := (setup p).signal (.inl v)
def clsEdge (p:PlaneCross.Address.Input) (w:Time p):(setup p).E:=(setup p).signal (clause p w)
def srcEnd (t:PlaneCross.Address.A p) (e:(setup p).E):ℕ:=Phase.port (oldState t) (oldPres t) e
def dstEnd (t:PlaneCross.Address.A p) (e:(setup p).E):ℕ:=Phase.port (nextState t) (nextPres t) e
def srcTrack (t:PlaneCross.Address.A p) (j:Fin (PlaneCross.Address.labels p t.val).length) (r:Fin 4):ℕ:=Phase.rail (oldState t) (oldPres t) j r
def dstTrack (t:PlaneCross.Address.A p) (j:Fin ((PlaneCross.Address.labels p t.val).length+1)) (r:Fin 4):ℕ:=Phase.rail (nextState t) (nextPres t) j r
theorem currentA (t:PlaneCross.Address.A p):varEdge p (OuterSkeleton.owner p.T (clock p t))=(setup p).signal (item t).val.1:=by
  rw [clock_left];rfl
theorem currentB (t:PlaneCross.Address.A p):clsEdge p (clock p t)=(setup p).signal (item t).val.2:=by
  rw [clock_right];rfl
theorem port_same (t:PlaneCross.Address.A p) (e:(setup p).E) (a:(oldState t).ports e≠Phase.a (oldState t) (item t))
    (b:(oldState t).ports e≠Phase.b (oldState t) (item t)):dstEnd t e=srcEnd t e:=by
  change Phase.port _ _ _=_
  rw [Phase.ports _ (oldPres t) (item t) (meetings t) (nodup t) e,
    if_neg (fun h=>a (congrArg (oldState t).ports h)),if_neg (fun h=>b (congrArg (oldState t).ports h))];rfl
theorem var_slot (t:PlaneCross.Address.A p):dstEnd t (varEdge p (OuterSkeleton.owner p.T (clock p t)))=
    ArcBank.ladderName (oldPres t).code.m (4*(meetings t).length) 0 1:=by
  rw [currentA,dstEnd,Phase.ports _ (oldPres t) (item t) (meetings t) (nodup t),if_pos rfl]
  change _=_+4*(4*(meetings t).length)+14*0+1;omega
theorem clause_slot (t:PlaneCross.Address.A p):dstEnd t (clsEdge p (clock p t))=
    ArcBank.ladderName (oldPres t).code.m (4*(meetings t).length) (4*(meetings t).length) 3:=by
  rw [currentB,dstEnd,Phase.ports _ (oldPres t) (item t) (meetings t) (nodup t),if_neg (fun eq=>(item t).property ((setup p).signal.injective eq).symm),if_pos rfl]
  change _=_+4*(4*(meetings t).length)+14*(4*(meetings t).length)+3;omega
theorem cut_slot (t:PlaneCross.Address.A p) (z:Cross p t) (r:Fin 4):
    dstTrack t (meetings t)[z].succ r=ArcBank.splitName (oldPres t).code.m (4*z.val+r.val) (remaining r):=by
  unfold dstTrack;rw [Phase.oldRailHit (oldState t) (oldPres t) (item t) (meetings t) (nodup t) z r]
  by_cases ev:r.val%2=1 <;>simp [ArcBank.splitName,remaining,ev]
theorem fresh_slot (t:PlaneCross.Address.A p) (r:Fin 4):
    dstTrack t 0 r=ArcBank.ladderName (oldPres t).code.m (4*(meetings t).length) (4*(meetings t).length) (rung r):=by
  unfold dstTrack;rw [Phase.freshRail (oldState t) (oldPres t) (item t) (meetings t) r]
  unfold ArcBank.ladderName;omega
theorem unchanged_slot (t:PlaneCross.Address.A p) (j:Fin (PlaneCross.Address.labels p t.val).length) (r:Fin 4) (no:j∉meetings t):
    dstTrack t j.succ r=srcTrack t j r:=Phase.oldRailMiss (oldState t) (oldPres t) (item t) (meetings t) (nodup t) j r no

structure Outside (t:PlaneCross.Address.A p) (u:ℕ):Prop where
  owners:∀v,u≠dstEnd t (varEdge p v)
  clauses:∀w,u≠dstEnd t (clsEdge p w)
  tracks:∀j r,u≠dstTrack t j r
theorem Outside.kept {t:PlaneCross.Address.A p} (S:At p t.val) (e:(oldState t).net.E)
    (a:e≠Phase.a (oldState t) (item t)) (b:e≠Phase.b (oldState t) (item t))
    (clean:∀z r,e≠PhaseGeometry.used (oldState t) (meetings t) z r) (ok:Outside t ((oldPres t).view.e e)):
    Follow p.T (S.pos ((oldState t).net.G.src e)) (S.pos ((oldState t).net.G.dst e)):=by
  apply S.resolved e
  · intro v eq;subst e;exact ok.owners v (port_same t _ a b).symm
  · intro w eq;subst e;exact ok.clauses w (port_same t _ a b).symm
  · intro j r eq;subst e
    have miss:j∉meetings t:=by
      intro h;obtain ⟨z,rfl⟩:=List.mem_iff_get.mp h;exact clean z r rfl
    exact ok.tracks j.succ r (unchanged_slot t j r miss).symm
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.Outside.kept

