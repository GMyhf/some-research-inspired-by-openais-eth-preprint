import Paper7.DegreeThreeRegularWeightedMatrix

/-! An explicit substitution on the two actual numbered matrices.
The old coordinates, the three public connector IDs and the last
index determine every weight independently of a tour or drawing. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Matrix
open PlaneDrawing PlaneDrawing.Numeric PlaneDrawing.RegularPlacement
open scoped Classical BigOperators
variable {R:Type} [CommSemiring R] (p:Inp) (w:Fin (old p).n→Fin (old p).n→R)
def specified (j:Fin 3):Fin (old p).n:=⟨name p j,small p j⟩
def writtenWeight (u v:Fin (output p).n):R:=
  if u.val<(old p).n then
    if v.val<(old p).n then w (indexed p u) (indexed p v) else w (specified p 1) (specified p 2)
  else 1
theorem old_cell (u v:Fin (old p).n):writtenWeight p w u.castSucc v.castSucc=w u v:=by
  simp only [writtenWeight,Fin.coe_castSucc,if_pos u.isLt,if_pos v.isLt,index]
theorem incoming_cell (u:Fin (old p).n):writtenWeight p w u.castSucc (Fin.last (old p).n)=w (specified p 1) (specified p 2):=by
  simp only [writtenWeight,Fin.coe_castSucc,Fin.val_last,if_pos u.isLt,lt_self_iff_false,if_false]
theorem outgoing_cell (v:Fin (output p).n):writtenWeight p w (Fin.last (old p).n) v=1:=by
  simp only [writtenWeight,Fin.val_last,lt_self_iff_false,if_false]
theorem recovered_id (P:Located p.T) (j:Fin 3):(Numeric.crossed p.T).vertices (pins P j)=specified p j:=
  Fin.ext (pin_id P j)
theorem written_eq (P:Located p.T):writtenWeight p w=newWeight p P w:=by
  funext x y;obtain ⟨u,rfl⟩:=(number p).surjective x;obtain ⟨v,rfl⟩:=(number p).surjective y
  rw [seen];rcases u with a|i
  · rcases v with b|j
    · exact old_cell p w _ _
    · have eq:j=0:=Subsingleton.elim _ _;subst j
      change writtenWeight p w ((Numeric.crossed p.T).vertices a).castSucc (Fin.last (old p).n)=
        w ((Numeric.crossed p.T).vertices (pins P 1)) ((Numeric.crossed p.T).vertices (pins P 2))
      rw [incoming_cell,recovered_id,recovered_id]
  · have eq:i=0:=Subsingleton.elim _ _;subst i;exact outgoing_cell p w _
theorem written_polynomial (live:p.T.Live):
    (∑q:GlobalParityHamiltonianHard.Supported (output p).edge,∏x,writtenWeight p w x (q.val x))=
      ∑q:GlobalParityHamiltonianHard.Supported (old p).edge,∏x,w x (q.val x):=by
  let P:=RegularPlacement.complete p.T live
  rw [written_eq p w P];exact actual_weighted p P w
theorem written_units (h:w (specified p 1) (specified p 2)=1):
    let a:=(specified p 0).castSucc;let b:=(specified p 1).castSucc;let c:=(specified p 2).castSucc;let x:=Fin.last (old p).n
    writtenWeight p w b c=1 ∧ writtenWeight p w b x=1 ∧ writtenWeight p w x c=1 ∧ writtenWeight p w x a=1:=
  ⟨(old_cell p w _ _).trans h,(incoming_cell p w _).trans h,outgoing_cell p w _,outgoing_cell p w _⟩
end Paper7.DegreeThreeHamiltonian.Regular.Matrix
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.written_polynomial
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.written_units
