import Paper7.DegreeThreePlaneOuterGallery

/-! A local directed segment remains the same segment, up to its
specified integer translation, in a glued rectangle. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
namespace Layout
variable {I J K:Type} {A:Layout I} {B:Layout J} {C:Layout K}
def Includes (B:Layout J) (A:Layout I) (t:Point):Prop:=∀x y,A.segment x y→B.segment (move t x) (move t y)

theorem Includes.refl (A:Layout I):Includes A A (0,0):=by intro x y m;simpa [move] using m

theorem Includes.comp {a b:Point} (large:Includes C B a) (small:Includes B A b):Includes C A (move a b):=by
  intro x y m;have h:=large _ _ (small _ _ m)
  simpa only [move,add_assoc] using h
end Layout
namespace Box
open Layout
variable {w h a b:ℕ}
theorem side_left (P:Box w h) (Q:Box a h):Includes (P.side Q).mesh P.mesh (0,0):=by
  intro x y l;apply (side_segments _ _ _ _).mpr;left;simpa [move] using l

theorem side_right (P:Box w h) (Q:Box a h):Includes (P.side Q).mesh Q.mesh (w,0):=by
  intro x y l;apply (side_segments _ _ _ _).mpr;exact .inr ⟨x,y,l,rfl,rfl⟩

theorem stack_lower (P:Box w h) (Q:Box w a):Includes (P.stack Q).mesh P.mesh (0,0):=by
  intro x y l;apply (stack_segments _ _ _ _).mpr;left;simpa [move] using l

theorem stack_upper (P:Box w h) (Q:Box w a):Includes (P.stack Q).mesh Q.mesh (0,h):=by
  intro x y l;apply (stack_segments _ _ _ _).mpr;exact .inr ⟨x,y,l,rfl,rfl⟩

theorem row (k:ℕ) (f:Fin k→Box w h) (i:Fin k):Includes (rows k f).mesh (f i).mesh (0,((h*i.val:ℕ):ℤ)):=by
  intro x y l;exact (row_segments _ _ _ _).mpr ⟨i,x,y,l,rfl,rfl⟩

theorem column (k:ℕ) (f:Fin k→Box w h) (i:Fin k):Includes (columns k f).mesh (f i).mesh (((w*i.val:ℕ):ℤ),0):=by
  intro x y l;exact (column_segments _ _ _ _).mpr ⟨i,x,y,l,rfl,rfl⟩
end Box
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Box.column
