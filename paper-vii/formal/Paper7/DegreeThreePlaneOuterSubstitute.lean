import Paper7.DegreeThreePlaneOuterCompose

/-! Replace each step of an actual finite nonempty route by the
measured path for that step. Private points in the old path remain
private at each concatenation. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Path
variable {X Y:Type} {R:X→X→Prop} {S:Y→Y→Prop} {temp:X→Prop} {soft:Y→Prop} {a b:X}

theorem substitute (P:Path R temp a b) (f:X→Y) (carry:∀u,temp u→soft (f u))
    (run:∀u v,R u v→Nonempty (Path S soft (f u) (f v))):Nonempty (Path S soft (f a) (f b)):=by
  have prefix_ (k:ℕ) (h:k+1≤P.length):Nonempty (Path S soft (f (P.point 0)) (f (P.point (k+1)))):=by
    induction k with
    | zero=>exact run _ _ (P.step 0 h)
    | succ k ih=>
      obtain ⟨left⟩:=ih (by omega)
      obtain ⟨right⟩:=run _ _ (P.step (k+1) (by omega))
      exact ⟨left.append right (carry _ (P.interior _ (by omega) (by omega)))⟩
  have eq:P.length-1+1=P.length:=by have:=P.positive;omega
  have h:=prefix_ (P.length-1) eq.le
  simpa only [eq,P.head,P.tail] using h
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Path
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Path.substitute
