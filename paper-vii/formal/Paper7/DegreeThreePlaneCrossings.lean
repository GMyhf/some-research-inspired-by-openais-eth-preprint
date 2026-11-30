import Paper7.DegreeThreePlaneRoutes

/-! The combinatorial crossing inventory is exact in both directions.
Each listed address occurs at a proper intersection in the open
interiors of both genuine real segments, not merely their boxes. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Routes
private theorem interior (x y z:ℤ) (lo:min x y<z) (hi:z<max x y):
    ∃t:ℝ,0<t ∧ t<1 ∧ (z:ℝ)=(1-t)*x+t*y:=by
  rcases le_total x y with le_|le_
  · rw [min_eq_left le_] at lo;rw [max_eq_right le_] at hi
    have a:(x:ℝ)<z:=by exact_mod_cast lo
    have b:(z:ℝ)<y:=by exact_mod_cast hi
    have d:0<(y:ℝ)-x:=by linarith
    refine ⟨((z:ℝ)-x)/(y-x),div_pos (by linarith) d,(div_lt_one d).mpr (by linarith),?_⟩
    field_simp [ne_of_gt d];ring
  · rw [min_eq_right le_] at lo;rw [max_eq_left le_] at hi
    have a:(y:ℝ)<z:=by exact_mod_cast lo
    have b:(z:ℝ)<x:=by exact_mod_cast hi
    have d:0<(x:ℝ)-y:=by linarith
    refine ⟨((x:ℝ)-z)/(x-y),div_pos (by linarith) d,(div_lt_one d).mpr (by linarith),?_⟩
    field_simp [ne_of_gt d];ring

def Inside (a b:Point) (p:RealPoint):Prop:=
  ∃t:ℝ,0<t ∧ t<1 ∧ p.1=(1-t)*a.1+t*b.1 ∧ p.2=(1-t)*a.2+t*b.2
theorem closed {a b:Point} {p:RealPoint} (h:Inside a b p):On a b p:=by
  obtain ⟨t,x,y,e,f⟩:=h;exact ⟨t,x.le,y.le,e,f⟩
variable {q:ℕ}
theorem hit (p:Plan q) (i:Fin q) (h:Fin q×Bool) (selected:crossing p (i,h)):
    Inside (vstart p i) (vstop p i) (real (center p (i,h))) ∧
      Inside (hstart p h) (hstop p h) (real (center p (i,h))):=by
  obtain ⟨_,left,right,low_,high_⟩:=selected
  have ends:=left.trans right
  obtain ⟨v,h₁,h₂,ey⟩:=interior _ _ _ low_ high_
  obtain ⟨u,h₃,h₄,ex⟩:=interior (hstart p h).1 (hstop p h).1 (lane i)
    (by simpa only [min_eq_left ends.le] using left) (by simpa only [max_eq_right ends.le] using right)
  constructor
  · refine ⟨v,h₁,h₂,?_,ey⟩;change (lane i:ℝ)=(1-v)*(lane i:ℝ)+v*lane i;ring
  · refine ⟨u,h₃,h₄,ex,?_⟩;change (level p h:ℝ)=(1-u)*(level p h:ℝ)+u*level p h;ring

theorem exact_list (p:Plan q) (i:Fin q) (h:Fin q×Bool) (different:i≠h.1):
    (i,h)∈all p ↔ ∃z:RealPoint,On (vstart p i) (vstop p i) z ∧ On (hstart p h) (hstop p h) z:=by
  simp only [all,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro sel;obtain ⟨v,u⟩:=hit p i h sel;exact ⟨_,closed v,closed u⟩
  · rintro ⟨z,v,u⟩;exact (actual p i h different z v u).2
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Routes
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Routes.exact_list
