import Paper7.DegreeThreePlaneFrame
import Paper7.DegreeThreePlaneArcRows

/-! All internal and boundary ladder arcs classified directly in the
numbered 68-edge exchange tile. The four source rungs of a shared
ladder run between its two sides. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Contact
open OuterSkeleton Numeric Numeric.ArcBank PlaneCross
def wire {A:Type} (v:Fin 8→A) (a b:A×A):Fin 14→A×A:=
  ![(a.1,v 0),(v 6,a.2),(b.1,v 7),(v 1,b.2),(v 0,v 1),(v 1,v 3),(v 2,v 0),
    (v 2,v 4),(v 3,v 2),(v 4,v 5),(v 5,v 3),(v 5,v 7),(v 6,v 4),(v 7,v 6)]
theorem mapped {A:Type} (f:ℕ→A) (n:ℕ) (a b:Numeric.ArcBank.Arc) (e:Fin 14):
    Prod.map f f (xorEnds n a b e)=wire (fun i=>f (n+i.val)) (Prod.map f f a) (Prod.map f f b) e:=by
  fin_cases e <;>rfl
def row (v:Fin 8):Fin 4:=⟨v.val/2,by have:=v.isLt;omega⟩
def combine {A:Type} (left right:Fin 4→A) (v:Fin 8):A:=if v.val%2=0 then left (row v) else right (row v)
def tip {A:Type} (f:Fin 2→A):A×A:=(f 0,f 1)
def middle (t:Fin 3) (e:Fin 14):Fin 40×Fin 40:=
  wire (combine (SwapTile.evenHalf t.castSucc) (SwapTile.oddHalf t.succ))
    (tip (SwapTile.diamond t.castSucc)) (tip (SwapTile.diamond t.succ)) e

abbrev Node:=Fin 2⊕Fin 4
def side (right:Bool):Fin 5→Node×Node:=if right then
  ![(.inl 0,.inr 3),(.inr 0,.inl 1),(.inr 0,.inr 1),(.inr 2,.inr 1),(.inr 2,.inr 3)]
  else ![(.inl 0,.inr 0),(.inr 3,.inl 1),(.inr 1,.inr 0),(.inr 1,.inr 2),(.inr 3,.inr 2)]
def sliceEdge (right:Bool):Fin 5→Fin 14:=if right then ![2,3,5,10,11] else ![0,1,6,7,12]
def loc (right:Bool):Node→Fin 40:=if right then
  Sum.elim (SwapTile.diamond 0) (SwapTile.oddHalf 0)
  else Sum.elim (SwapTile.diamond 3) (SwapTile.evenHalf 3)
theorem classified:∀e:Fin 14,(∃r:Fin 4,e=rung r) ∨ (∃b j,e=sliceEdge b j):=by decide

theorem sides {A:Type} (la lb:Fin 2→A) (u v:Fin 4→A) (b:Bool) (j:Fin 5):
    wire (combine u v) (tip la) (tip lb) (sliceEdge b j)=
    Prod.map (if b then Sum.elim lb v else Sum.elim la u) (if b then Sum.elim lb v else Sum.elim la u) (side b j):=by
  cases b <;>fin_cases j <;>rfl
theorem beam {A:Type} (la lb:Fin 2→A) (u v:Fin 4→A) (r:Fin 4):
    wire (combine u v) (tip la) (tip lb) (rung r)=dir r (u r.rev) (v r.rev):=by fin_cases r <;>rfl

def isEdge (p:Fin 40×Fin 40):Prop:=∃e:Fin 68,SwapTile.graph.src e=Anchor.inner p.1 ∧ SwapTile.graph.dst e=Anchor.inner p.2
instance (p:Fin 40×Fin 40):Decidable (isEdge p):=by unfold isEdge;infer_instance
set_option maxRecDepth 16000 in
theorem midEdge:∀t e,isEdge (middle t e):=by decide
set_option maxRecDepth 16000 in
theorem endEdge:∀b j,isEdge (Prod.map (loc b) (loc b) (side b j)):=by decide

variable {n m:ℕ} {T:ExactTable n m}
theorem drawn {p:Fin 40×Fin 40} (edge:isEdge p) (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m)
    (placed:(Mesh.Board.source T)[c.val]=.swap lo room):Step T (.inside c p.1) (.inside c p.2):=by
  obtain ⟨e,h,g⟩:=edge
  have q:=Step.switch (T:=T) c lo room placed e
  rw [h,g,Anchor.at_inner,Anchor.at_inner] at q
  exact q
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Contact
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Contact.midEdge
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Contact.endEdge
