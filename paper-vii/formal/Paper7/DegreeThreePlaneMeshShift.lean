import Paper7.DegreeThreePlaneMesh
import Mathlib.Tactic.Ring

/-! Translated pieces remain genuine real-segment embeddings. A
certified polygonal drawing supplies every one of its segments and
private bends to a mesh, without losing the port vertices. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
abbrev move (a p:Point):Point:=(a.1+p.1,a.2+p.2)
def undo (a:Point) (p:RealPoint):RealPoint:=(p.1-a.1,p.2-a.2)
private theorem move_inj (a:Point):Function.Injective (move a):=by
  intro x y eq;exact Prod.ext (Int.add_left_cancel (congrArg Prod.fst eq)) (Int.add_left_cancel (congrArg Prod.snd eq))
@[simp] theorem shifted (q:Axis) (a v:Point):coord q (move a v)=coord q a+coord q v:=by cases q <;>rfl
@[simp] theorem undo_vertex (a v:Point):undo a (real (move a v))=real v:=by
  apply Prod.ext <;>simp [undo,real]
private theorem on_shift (a:Point) {u v:Point} {p:RealPoint} (h:On (move a u) (move a v) p):On u v (undo a p):=by
  obtain ⟨t,lo,hi,x,y⟩:=h
  simp only [Int.cast_add] at x y
  refine ⟨t,lo,hi,?_,?_⟩
  · change p.1-a.1=_;rw [x];ring
  · change p.2-a.2=_;rw [y];ring
private theorem eq_shift (a:Point) {p:RealPoint} {v:Point} (eq:undo a p=real v):p=real (move a v):=by
  have hx:=congrArg Prod.fst eq;have hy:=congrArg Prod.snd eq
  change p.1-a.1=v.1 at hx;change p.2-a.2=v.2 at hy
  apply Prod.ext <;>simp only [real,Int.cast_add] <;>linarith
private theorem at_shift (a:Point) {p:RealPoint} {u v:Point} (h:At (undo a p) u v):At p (move a u) (move a v):=
  h.imp (eq_shift a) (eq_shift a)

namespace Layout
variable {I:Type}
def shift (A:Layout I) (a:Point):Layout I where
  vertex v:=∃w,A.vertex w ∧ move a w=v
  s e:=move a (A.s e)
  d e:=move a (A.d e)
  endpoints e:=⟨⟨_,(A.endpoints e).1,rfl⟩,⟨_,(A.endpoints e).2.1,rfl⟩,fun eq=>(A.endpoints e).2.2 (move_inj _ eq)⟩
  clear:=by
    rintro e v ⟨w,mem,rfl⟩ h
    apply at_shift a
    have g:=on_shift a h
    rw [undo_vertex] at g ⊢
    exact A.clear _ _ mem g
  separate:=by
    intro e f ne p h z
    have rest:=A.separate e f ne (undo a p) (on_shift a h) (on_shift a z)
    exact ⟨at_shift a rest.1,at_shift a rest.2⟩

theorem shift_below {A:Layout I} {q:Axis} {c:ℤ} (h:Below A q c) (a:Point):Below (shift A a) q (coord q a+c) where
  bound:=by rintro _ ⟨w,m,rfl⟩;rw [shifted];exact Int.add_le_add_left (h.bound _ m) _
  strict:=by intro e;change coord q (move a (A.s e)) < _ ∨ coord q (move a (A.d e)) < _;simp only [shifted,Int.add_lt_add_iff_left];exact h.strict e

theorem shift_above {A:Layout I} {q:Axis} {c:ℤ} (h:Above A q c) (a:Point):Above (shift A a) q (coord q a+c) where
  bound:=by rintro _ ⟨w,m,rfl⟩;rw [shifted];exact Int.add_le_add_left (h.bound _ m) _
  strict:=by intro e;change _ < coord q (move a (A.s e)) ∨ _ < coord q (move a (A.d e));simp only [shifted,Int.add_lt_add_iff_left];exact h.strict e

variable {V E:Type}
def drawing {G:Graph V E} (D:Drawing G):Layout (Arc D.bends) where
  vertex p:=∃v,D.pos v=p
  s i:=D.pos (start G D.bends i)
  d i:=D.pos (stop G D.bends i)
  endpoints i:=⟨⟨_,rfl⟩,⟨_,rfl⟩,fun eq=>D.nonzero i (D.unique_ eq)⟩
  clear:=by
    rintro i _ ⟨v,rfl⟩ on_
    exact (D.noVertex i v on_).imp (congrArg (real∘D.pos)) (congrArg (real∘D.pos))
  separate:=by
    intro i j ne p h z
    obtain ⟨v,v1,v2,rfl⟩:=D.noCross i j ne p h z
    exact ⟨v1.imp (congrArg (real∘D.pos)) (congrArg (real∘D.pos)),v2.imp (congrArg (real∘D.pos)) (congrArg (real∘D.pos))⟩
end Layout
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Layout.shift
