import Paper7.DegreeThreeTour
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Named finite polygonal plane drawings. An edge is the ordered path
through its own private bend vertices. Intersection is interpreted on
the closed real line segments, including pairs of nonadjacent segments
of the same edge. Isolated vertices may not sit on another edge. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing
abbrev Point:=ℤ×ℤ
abbrev RealPoint:=ℝ×ℝ
def real (a:Point):RealPoint:=(a.1,a.2)
def On (a b:Point) (p:RealPoint):Prop:=
  ∃t:ℝ,0≤t ∧ t≤1 ∧ p.1=(1-t)*a.1+t*b.1 ∧ p.2=(1-t)*a.2+t*b.2

variable {V E:Type}
abbrev Node (V:Type) {E:Type} (n:E→ℕ):=V⊕(Σe,Fin (n e))
abbrev Arc {E:Type} (n:E→ℕ):=Σe,Fin (n e+1)
def start (G:Graph V E) (n:E→ℕ) (a:Arc n):Node V n:=
  Fin.cases (.inl (G.src a.1)) (fun i=>.inr ⟨a.1,i⟩) a.2
def stop (G:Graph V E) (n:E→ℕ) (a:Arc n):Node V n:=
  Fin.lastCases (.inl (G.dst a.1)) (fun i=>.inr ⟨a.1,i⟩) a.2
def incident (G:Graph V E) (n:E→ℕ) (a:Arc n) (v:Node V n):Prop:=v=start G n a ∨ v=stop G n a

structure Drawing (G:Graph V E) where
  bends:E→ℕ
  pos:Node V bends→Point
  unique_:Function.Injective pos
  nonzero:∀i:Arc bends,start G bends i≠stop G bends i
  noVertex:∀i v,On (pos (start G bends i)) (pos (stop G bends i)) (real (pos v))→incident G bends i v
  noCross:∀(i j:Arc bends),i≠j→∀p:RealPoint,On (pos (start G bends i)) (pos (stop G bends i)) p→
    On (pos (start G bends j)) (pos (stop G bends j)) p→∃v:Node V bends,incident G bends i v ∧ incident G bends j v ∧ p=real (pos v)

def Planar (G:Graph V E):Prop:=Nonempty (Drawing G)

def low (a b:Point):Point:=(min a.1 b.1,min a.2 b.2)
def high (a b:Point):Point:=(max a.1 b.1,max a.2 b.2)
def boxed (a b:Point) (p:Point):Prop:=(low a b).1≤p.1 ∧ p.1≤(high a b).1 ∧ (low a b).2≤p.2 ∧ p.2≤(high a b).2
instance (a b p:Point):Decidable (boxed a b p):=by unfold boxed;infer_instance

def realBox (a b:Point) (p:RealPoint):Prop:=((low a b).1:ℝ)≤p.1 ∧ p.1≤(high a b).1 ∧ ((low a b).2:ℝ)≤p.2 ∧ p.2≤(high a b).2
private theorem interval (a b:ℤ) (t:ℝ) (ht:0≤t) (hi:t≤1):
    (min a b:ℤ)≤(1-t)*(a:ℝ)+t*b ∧ (1-t)*(a:ℝ)+t*b≤(max a b:ℤ):=by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    have hab:(a:ℝ)≤b:=by exact_mod_cast h
    constructor <;>nlinarith [mul_nonneg (sub_nonneg.mpr hab) ht,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hi)]
  · rw [min_eq_right h,max_eq_left h]
    have hab:(b:ℝ)≤a:=by exact_mod_cast h
    constructor <;>nlinarith [mul_nonneg (sub_nonneg.mpr hab) ht,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hi)]
theorem on_box {a b:Point} {p:RealPoint} (h:On a b p):realBox a b p:=by
  obtain ⟨t,ht,hi,hx,hy⟩:=h
  have x:=interval a.1 b.1 t ht hi
  have y:=interval a.2 b.2 t ht hi
  exact ⟨hx ▸ x.1,hx ▸ x.2,hy ▸ y.1,hy ▸ y.2⟩
theorem on_integer {a b p:Point} (h:On a b (real p)):boxed a b p:=by
  obtain ⟨l,r,d,u⟩:=on_box h
  dsimp only [real] at l r d u
  exact ⟨by exact_mod_cast l,by exact_mod_cast r,by exact_mod_cast d,by exact_mod_cast u⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.on_integer
