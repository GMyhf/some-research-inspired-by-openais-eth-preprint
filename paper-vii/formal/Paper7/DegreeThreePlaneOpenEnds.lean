import Paper7.DegreeThreePlaneSeamSides
import Paper7.DegreeThreePlaneFaceRead

/-! The currently advertised original ports and four-wire tails have
the required endpoints even when those edges are provisionally open.
These identities are simultaneous with the classification of the
other live arcs of the same partially drawn graph. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
open OuterSkeleton Numeric Numeric.Trace Numeric.ArcBank Contact PlaneCross
open scoped Classical
variable {n m:ℕ} {T:ExactTable n m} {L:Type} {W:Wired L} {ps:List (Wired.Pair L)}
variable (s:Growing.State W ps) (P:Presentation s.net) (p:Wired.Pair L) (xs:List (Fin ps.length))
variable (F:Frame T xs.length) (old:s.net.V→Address T)

theorem seam_read (no:xs.Nodup) (z:Fin (xs.length+1)) (v:Fin 14):
    Prod.map (F.name P old) (F.name P old)
      (ends (Phase.next s P p xs).code (ladderName P.code.m (4*xs.length) (4*z.val) v))=
    F.channel z (prior s old (Phase.a s p)) (prior s old (Phase.b s p)) v:=by
  let i:Fin (4*xs.length+1):=⟨4*z.val,by have:=z.isLt;omega⟩
  calc _=Prod.map (F.name P old) (F.name P old) (ladderArc P.code.n (4*xs.length)
          (host P (Phase.a s p)) (host P (Phase.b s p)) i.val v):=
        congrArg _ (ladder_read s P p xs no i v)
       _= _:=F.mapped_seam P old (Phase.a s p) (Phase.b s p) z v

theorem fresh_ends (no:xs.Nodup) (r:Fin 4):
    output s P p xs F old ((Growing.add s p xs).tracks ((0:Fin (ps.length+1)),r))=
    dir r (F.before (Fin.last xs.length) r) (F.half true r):=by
  rw [←names]
  change Prod.map _ _ (ends _ (Phase.rail (Growing.add s p xs) (Phase.next s P p xs) (0:Fin (ps.length+1)) r))=_
  rw [Phase.freshRail s P p xs r]
  have eq:P.code.m+72*xs.length+(rung r).val=ladderName P.code.m (4*xs.length) (4*(Fin.last xs.length).val) (rung r):=by
    dsimp [ladderName];omega
  rw [eq,seam_read s P p xs F old no,F.rung_,Frame.after_,dif_pos (show (Fin.last xs.length).val=xs.length from rfl)]

theorem missed_ends (no:xs.Nodup) (j:Fin ps.length) (r:Fin 4) (miss:j∉xs):
    output s P p xs F old ((Growing.add s p xs).tracks (j.succ,r))=
    prior s old (s.tracks (j,r)):=
  saved s P p xs F old _ _ (Phase.oldRailMiss s P p xs no j r miss)

theorem hit_ends (no:xs.Nodup) (z:Fin xs.length) (r:Fin 4):
    output s P p xs F old ((Growing.add s p xs).tracks (xs[z].succ,r))=
    oldCut s xs F old z r (decide (r.val%2=1)):=by
  rw [←names]
  change Prod.map _ _ (ends _ (Phase.rail (Growing.add s p xs) (Phase.next s P p xs) xs[z].succ r))=_
  rw [Phase.oldRailHit s P p xs no z r]
  apply (congrArg (fun u=>Prod.map (F.name P old) (F.name P old) (ends (Phase.next s P p xs).code u)) ?_).trans
    (cut_read s P p xs F old no z r _)
  simp only [splitName,decide_eq_true_eq]

theorem port_ends (no:xs.Nodup) (e:W.E):
    output s P p xs F old ((Growing.add s p xs).ports e)=
      if e=W.signal p.val.1 then (F.half false 0,(prior s old (s.ports e)).2) else
      if e=W.signal p.val.2 then (F.half true 3,(prior s old (s.ports e)).2) else prior s old (s.ports e):=by
  have index:=Phase.ports s P p xs no e
  by_cases left:e=W.signal p.val.1
  · subst e
    rw [if_pos rfl] at index ⊢
    let z:Fin (xs.length+1):=0
    have row:=seam_read s P p xs F old no z (sliceEdge false 1)
    rw [F.slice,F.first_side _ _ _ rfl] at row
    have eq:Phase.port (Growing.add s p xs) (Phase.next s P p xs) (W.signal p.val.1)=
        ladderName P.code.m (4*xs.length) (4*z.val) (sliceEdge false 1):=by
      rw [index];change _=P.code.m+4*(4*xs.length)+14*(4*0)+1;omega
    rw [←names];change Prod.map _ _ (ends _ (Phase.port _ _ _))=_
    rw [eq];exact row
  by_cases right:e=W.signal p.val.2
  · subst e
    rw [if_neg left,if_pos rfl] at index ⊢
    let z:=Fin.last xs.length
    have row:=seam_read s P p xs F old no z (sliceEdge true 1)
    rw [F.slice,F.last_side _ _ _ rfl] at row
    have eq:Phase.port (Growing.add s p xs) (Phase.next s P p xs) (W.signal p.val.2)=
        ladderName P.code.m (4*xs.length) (4*z.val) (sliceEdge true 1):=by
      rw [index];change _=P.code.m+4*(4*xs.length)+14*(4*xs.length)+3;omega
    rw [←names];change Prod.map _ _ (ends _ (Phase.port _ _ _))=_
    rw [eq];exact row
  · rw [if_neg left,if_neg right] at index ⊢
    exact saved s P p xs F old _ _ index
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.port_ends
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.hit_ends
