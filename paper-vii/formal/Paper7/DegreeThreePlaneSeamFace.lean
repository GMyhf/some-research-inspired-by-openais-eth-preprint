import Paper7.DegreeThreePlaneSeamSides
import Paper7.DegreeThreePlaneFaceRead

/-! The exact open faces of a shared ladder, including its actual
variable/cell and clause/cell junctions. The case of a single ladder
and no exchange uses both original end pieces. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
open OuterSkeleton Numeric Numeric.Trace Numeric.ArcBank Contact PlaneCross
variable {n m:ℕ} {T:ExactTable n m} {L:Type} {W:Wired L} {ps:List (Wired.Pair L)}
variable (s:Growing.State W ps) (P:Presentation s.net) (p:Wired.Pair L) (xs:List (Fin ps.length))
variable (F:Frame T xs.length) (old:s.net.V→Address T)
abbrev A:=prior s old (Phase.a s p)
abbrev B:=prior s old (Phase.b s p)
abbrev addr (z:Fin (xs.length+1)) (v:Fin 14):=ladderName P.code.m (4*xs.length) (4*z.val) v

theorem boundary_left (z:Fin (xs.length+1)) (first:z.val=0) (j:Fin 5):
    Face s P p xs F old (addr s P xs z (sliceEdge false j))
      (Prod.map (F.boundarySide false (A s p old)) (F.boundarySide false (A s p old)) (side false j)):=by
  unfold addr;rw [first,Nat.mul_zero]
  fin_cases j
  · exact .varIn
  · exact .varOut
  · exact .privateArc _ _ _ (Step.flank false F.occ 2)
  · exact .privateArc _ _ _ (Step.flank false F.occ 1)
  · exact .privateArc _ _ _ (Step.flank false F.occ 0)

theorem boundary_right (z:Fin (xs.length+1)) (last:z.val=xs.length) (j:Fin 5):
    Face s P p xs F old (addr s P xs z (sliceEdge true j))
      (Prod.map (F.boundarySide true (B s p old)) (F.boundarySide true (B s p old)) (side true j)):=by
  unfold addr;rw [last]
  fin_cases j
  · exact .clauseIn
  · exact .clauseOut
  · exact .privateArc _ _ _ (Step.flank true F.occ 0)
  · exact .privateArc _ _ _ (Step.flank true F.occ 1)
  · exact .privateArc _ _ _ (Step.flank true F.occ 2)

theorem tile_face (placed:F.Placed) (j:Fin xs.length) (u:ℕ) (ar:Fin 40×Fin 40) (edge:isEdge ar):
    Face s P p xs F old u (.inside (F.columns j) ar.1,.inside (F.columns j) ar.2):=by
  obtain ⟨lo,r,h⟩:=placed j
  exact .privateArc _ _ _ (drawn edge _ lo r h)

theorem seam_face (placed:F.Placed) (z:Fin (xs.length+1)) (v:Fin 14):
    Face s P p xs F old (addr s P xs z v) (F.channel z (A s p old) (B s p old) v):=by
  obtain ⟨r,rfl⟩|⟨b,j,rfl⟩:=classified v
  · rw [F.rung_];exact .wire z r
  · rw [F.slice]
    cases b with
    | false=>
      by_cases h:z.val=0
      · rw [F.first_side _ _ _ h];exact boundary_left s P p xs F old z h j
      · rw [F.left_site _ _ _ h]
        exact tile_face s P p xs F old placed _ _ (Prod.map (loc false) (loc false) (side false j)) (endEdge false j)
    | true=>
      by_cases h:z.val=xs.length
      · rw [F.last_side _ _ _ h];exact boundary_right s P p xs F old z h j
      · rw [F.right_site _ _ _ h]
        exact tile_face s P p xs F old placed _ _ (Prod.map (loc true) (loc true) (side true j)) (endEdge true j)

theorem ladder_face (no:xs.Nodup) (placed:F.Placed) (i:Fin (4*xs.length+1)) (v:Fin 14):
    Face s P p xs F old (ladderName P.code.m (4*xs.length) i.val v)
      (Prod.map (F.name P old) (F.name P old) (ends (Phase.next s P p xs).code (ladderName P.code.m (4*xs.length) i.val v))):=by
  rw [ladder_read s P p xs no]
  by_cases zero:i.val%4=0
  · let z:Fin (xs.length+1):=⟨i.val/4,by have:=i.isLt;omega⟩
    have eq:i.val=4*z.val:=by dsimp [z];omega
    rw [eq,Frame.mapped_seam];exact seam_face s P p xs F old placed z v
  · let j:Fin xs.length:=⟨i.val/4,by have:=i.isLt;omega⟩
    let r:Fin 3:=⟨i.val%4-1,by omega⟩
    have eq:i.val=4*j.val+r.val+1:=by dsimp [j,r];omega
    rw [eq,Frame.mapped_middle]
    exact tile_face s P p xs F old placed j _ (Contact.middle r v) (midEdge r v)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.ladder_face
