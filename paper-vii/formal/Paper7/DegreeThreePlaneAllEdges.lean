import Paper7.DegreeThreePlaneSeamFace

/-! Every actual edge at a chronological stage has one of the
documented permanent endpoint pairs. The proof inspects all enabled
slots in the ordinary graph; a caller supplies only placement of the
actual exchange columns, and the former vertex coordinates. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
open OuterSkeleton Numeric Numeric.Trace Numeric.ArcBank PlaneCross
open scoped Classical
variable {n m:ℕ} {T:ExactTable n m} {L:Type} {W:Wired L} {ps:List (Wired.Pair L)}
variable (s:Growing.State W ps) (P:Presentation s.net) (p:Wired.Pair L) (xs:List (Fin ps.length))
variable (F:Frame T xs.length) (old:s.net.V→Address T)

theorem all_edges (no:xs.Nodup) (placed:F.Placed) (e:(Growing.add s p xs).net.E):
    Face s P p xs F old ((Phase.next s P p xs).view.e e) (output s P p xs F old e):=by
  let es:=Phase.seg s xs;let a:=Phase.a s p;let b:=Phase.b s p;let N:=Phase.next s P p xs
  have k:es.length=4*xs.length:=Growing.across_length s xs
  have pick (u:ℕ) (val:Numeric.ArcBank.Arc) (h:Form P a b es u val) (exact_:val=ends N.code u):
      Face s P p xs F old u (Prod.map (F.name P old) (F.name P old) val):=by
    cases h with
    | kept v ha hb free=>
      rw [F.host_end]
      apply Face.kept v ha hb
      intro j r eq
      have read:Trace.tracks a es (4*j.val+r.val)=used s xs j r:=congrArg Prod.fst (data_index s xs a j r)
      exact free (4*j.val+r.val) (Four.index xs (cell s) j r).isLt (eq.trans read.symm)
    | cut i exit_=>
      let d:=Four.decode xs (cell s) i
      have eq:i.val=4*d.1.val+d.2.val:=congrArg Fin.val (Four.back xs (cell s) i).symm
      rw [exact_,eq,cut_read s P p xs F old no]
      exact .cut d.1 d.2 exit_
    | ladder i v=>
      let j:Fin (4*xs.length+1):=⟨i.val,by have:=i.isLt;omega⟩
      have eq:ladderName P.code.m es.length i.val v=ladderName P.code.m (4*xs.length) j.val v:=
        congrArg (fun l=>ladderName P.code.m l i.val v) k
      rw [exact_,eq]
      exact ladder_face s P p xs F old no placed j v
  rw [←names]
  apply pick
  · exact inventory P a b es (Growing.signals s p).property (Phase.fresh s p xs no)
      (Phase.away s p xs _) (Phase.away s p xs _) (N.view.e e) (N.view.e_lt e) (N.view.live e)
  · rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.all_edges
