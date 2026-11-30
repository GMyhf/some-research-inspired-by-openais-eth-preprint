import Paper7.FourCloneMomentCollisionTerms
import Paper7.FourCloneMomentExpectation

/-! The actual deterministic layout tape scans the original
graph's primitive words and its population of real implications.
Every visit to the conditional-expectation objective enumerates
only the local twelve-block collision terms. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF LocalLaw MainAverage Conditional CollisionTerms
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3) {n q k:ℕ}
variable (ids:Key G K≃Fin n) (letters:Tape k≃Fin q)
def wireTerms:List (Term n q 12):=collisions ids letters (wire G key regular) (atWire G key regular) (wire_count G key regular)
def markTerms:List (Term n q 12):=collisions ids letters (fun x u=>wire G key regular x (selected G u))
  (fun u=>atWire G key regular (selected G u)) (fun u=>wire_count G key regular (selected G u))
def layoutTerms:=wireTerms G key regular ids letters++markTerms G key regular ids letters
def publicSeed (p:0<q):Key G K→Tape k:=read ids letters (output (layoutTerms G key regular ids letters) p)
omit [Fintype K] in
theorem size_terms:(layoutTerms G key regular ids letters).length=(Fintype.card (Wire G))^2+(Fintype.card (V×Fin 4))^2:=by
  rw [layoutTerms,List.length_append];change (collisions ..).length+(collisions ..).length=_;rw [CollisionTerms.count,CollisionTerms.count]
theorem certified (p:0<q) (pairs:twoPins key):
    objective G key regular (publicSeed G key regular ids letters p)≤504*(Fintype.card (Wire G):ℚ):=by
  let T:=layoutTerms G key regular ids letters
  let C:=SourceSeats.Cell (k+1) 64
  let shift:=(Fintype.card (Wire G):ℚ)^2/Fintype.card C+(Fintype.card (V×Fin 4):ℚ)^2/Fintype.card C
  have recover(x:Fin n→Fin q):(whole T x:ℚ)=objective G key regular (read ids letters x)+shift:=by
    have a:=whole_eq ids letters (wire G key regular) (atWire G key regular) (wire_sees G key regular) (wire_count G key regular) x
    have b:=whole_eq ids letters (fun z u=>wire G key regular z (selected G u)) (fun u=>atWire G key regular (selected G u))
      (fun u=>wire_sees G key regular (selected G u)) (fun u=>wire_count G key regular (selected G u)) x
    have add:whole T x=whole (wireTerms G key regular ids letters) x+whole (markTerms G key regular ids letters) x:=by simp [T,layoutTerms,whole]
    rw [add,Int.cast_add];change (whole (collisions ..) x:ℚ)+(whole (collisions ..) x:ℚ)=_
    rw [a,b,objective,energy_formula,energy_formula];unfold shift;ring
  letI:NeZero q:=⟨Nat.ne_of_gt p⟩
  have at_:=output_mean p T
  simp_rw [recover] at at_
  rw [mean_add,mean_const,reindex (read ids letters) (objective G key regular)] at at_
  exact (le_of_add_le_add_right at_).trans (expected G key regular k pairs)
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.certified
#print axioms Paper7.FourCloneMoment.Label.size_terms
