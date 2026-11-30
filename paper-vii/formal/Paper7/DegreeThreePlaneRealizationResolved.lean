import Paper7.DegreeThreePlaneRealizationFront
import Paper7.DegreeThreePlaneAllEdges

/-! Every edge outside the new unresolved ports and track tails follows
the directed skeleton. The proof exhausts the locally verified actual
edges, including both split ends and all link-seam directions. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross Numeric OuterSkeleton PhaseGeometry
open scoped Classical
variable {p:PlaneCross.Address.Input} {t:PlaneCross.Address.A p}
theorem was_var (S:At p t.val) (v:Fin p.n):prior (oldState t) S.pos ((oldState t).ports (varEdge p v))=
    (Outer.left p.T t.val v,.base (Base.variable_ v 1)):=S.variable_ v
theorem was_cls (S:At p t.val) (w:Time p):prior (oldState t) S.pos ((oldState t).ports (clsEdge p w))=
    (clauseStart p t.val w,clauseOut p w):=S.clause_ w
theorem was_A (S:At p t.val):prior (oldState t) S.pos (Phase.a (oldState t) (item t))=
    (Outer.left p.T t.val (OuterSkeleton.owner p.T (clock p t)),.base (Base.variable_ (OuterSkeleton.owner p.T (clock p t)) 1)):=by
  have h:=was_var S (OuterSkeleton.owner p.T (clock p t));rw [currentA] at h;exact h
theorem was_B (S:At p t.val):prior (oldState t) S.pos (Phase.b (oldState t) (item t))=(clauseIn p (clock p t),clauseOut p (clock p t)):=by
  have h:=was_cls S (clock p t);rw [currentB,unborn_clause] at h;exact h
theorem was_rail (S:At p t.val) (j:Fin (PlaneCross.Address.labels p t.val).length) (r:Fin 4):
    prior (oldState t) S.pos ((oldState t).tracks (j,r))=
    dir r (tail p (width p t.val) (oldTime p t.val j) r) (.half true (oldTime p t.val j) r):=by
  have h:=S.rail_ j (by rw [birth_len];exact j.isLt) r
  simpa only [birth_at] using h
theorem was_cut (S:At p t.val) (z:Cross p t) (r:Fin 4) (out:Bool):
    oldCut (oldState t) (meetings t) (frame p t) S.pos z r out=piece t z r out:=by
  have h:=was_rail S (meetings t)[z] r
  unfold oldCut piece used
  rw [h];rfl
theorem resolved_face (ways:Connections p) (S:At p t.val) {u:ℕ} {a:Bank p×Bank p}
    (edge:Face (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos u a) (ok:Outside t u):
    Follow p.T a.1 a.2:=by
  cases edge with
  | kept e na nb clean=>exact ok.kept S e na nb clean
  | cut z r out=>
    rw [was_cut];apply cut_drawn ways
    intro eq;subst out;exact ok.tracks (meetings t)[z].succ r (cut_slot t z r).symm
  | varIn=>rw [was_A];exact .one (Outer.inlet p.T (clock p t))
  | varOut=>exact (ok.owners _ (var_slot t).symm).elim
  | clauseIn=>rw [was_B];exact .one (.clauseIn (clock p t))
  | clauseOut=>exact (ok.clauses _ (clause_slot t).symm).elim
  | wire z r=>
    by_cases end_:z.val=(meetings t).length
    · have eq:z=Fin.last (meetings t).length:=Fin.ext end_
      subst z;exact (ok.tracks 0 r (fresh_slot t r).symm).elim
    · exact new_arrives ways t z (by change z.val < (meetings t).length;have b:=z.isLt;omega) r
  | privateArc _ _ _ drawn=>exact .one drawn
theorem resolved_actual (ways:Connections p) (S:At p t.val) (e:(nextState t).net.E)
    (owners:∀v,e≠(nextState t).ports (varEdge p v)) (clauses:∀w,e≠(nextState t).ports (clsEdge p w))
    (rails:∀j r,e≠(nextState t).tracks (j,r)):
    Follow p.T (vertex t S ((nextState t).net.G.src e)) (vertex t S ((nextState t).net.G.dst e)):=by
  apply resolved_face ways S (all_edges (oldState t) (oldPres t) (item t) (meetings t) (frame p t) S.pos (nodup t) (frame_placed p t) e)
  exact ⟨fun v h=>owners v ((nextPres t).view.e_inj h),fun w h=>clauses w ((nextPres t).view.e_inj h),
    fun j r h=>rails j r ((nextPres t).view.e_inj h)⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.resolved_actual

