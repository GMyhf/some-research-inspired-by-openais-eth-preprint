import Paper7.AlgebraEuclideanNetwork
import Mathlib.Data.Fintype.Pi

/-! GB2's independent edge labels, with the actual vertex-locals tuples.
No global edge label is shared by distinct physical edges. -/
namespace Paper7.GlobalEdge
open scoped BigOperators
variable {V E : Type} 
variable (p : E → Bool → V) (q : ℕ)
abbrev Half := E → Bool → Fin q
abbrev Global := E → Fin q
abbrev Local (v : V) := EuclideanCuts.Local (fun _ : E => q) p v
abbrev Tuples := (v : V) → Local p q v
abbrev Raw := (v : V) × Local p q v

def consistent (x : Half (E:=E) q) : Prop := ∀ e, x e false=x e true

def diagonal (σ : Global (E:=E) q) : Half (E:=E) q := fun e _ => σ e

def locals (x : Half (E:=E) q) : Tuples p q := fun _ e b _ => x e b

def flatten (a : Tuples p q) : Half (E:=E) q := fun e b => a (p e b) e b rfl

theorem flatten_local (x : Half (E:=E) q) : flatten p q (locals p q x)=x := rfl

theorem local_flatten (a : Tuples p q) : locals p q (flatten p q a)=a := by
  funext v e b h
  subst v
  rfl

theorem local_injective : Function.Injective (locals p q) :=
  fun _ _ h => congrArg (flatten p q) h

theorem diagonal_injective : Function.Injective (diagonal (E:=E) q) :=
  fun _ _ h => funext (fun e => congrFun (congrFun h e) false)

theorem consistent_iff (x : Half (E:=E) q) :
    consistent q x ↔ diagonal q (fun e => x e false)=x := by
  constructor
  · intro h
    funext e b
    cases b
    · rfl
    · exact h e
  · intro h e
    exact (congrFun (congrFun h e) false).symm.trans (congrFun (congrFun h e) true)

theorem consistent_diagonal (σ : Global (E:=E) q) : consistent q (diagonal q σ) := fun _ => rfl

def compatible (a : Tuples p q) := consistent q (flatten p q a)

def mix (c : V → Bool) (x y : Half (E:=E) q) : Half (E:=E) q :=
  fun e b => if c (p e b) then x e b else y e b

def Rectangle (c : V → Bool) (Q : Half (E:=E) q → Prop) : Prop :=
  ∀ x y, Q x → Q y → Q (mix p q c x y)

def actualRectangle (c : V → Bool)
    (L : ((v : {v // c v=true}) → Local p q v.val) → Prop)
    (R : ((v : {v // c v=false}) → Local p q v.val) → Prop)
    (x : Half (E:=E) q) : Prop :=
  L (fun v => locals p q x v.val) ∧ R (fun v => locals p q x v.val)

theorem actual_rectangle (c : V → Bool)
    (L : ((v : {v // c v=true}) → Local p q v.val) → Prop)
    (R : ((v : {v // c v=false}) → Local p q v.val) → Prop) :
    Rectangle p q c (actualRectangle p q c L R) := by
  intro x y hx hy
  have left : (fun v : {v // c v=true} => locals p q (mix p q c x y) v.val)=
      (fun v : {v // c v=true} => locals p q x v.val) := by
    funext v e b h
    simp only [locals,mix,h,v.property,if_true]
  have right : (fun v : {v // c v=false} => locals p q (mix p q c x y) v.val)=
      (fun v : {v // c v=false} => locals p q y v.val) := by
    funext v e b h
    simp only [locals,mix,h,v.property,Bool.false_eq_true,if_false]
  exact ⟨left ▸ hx.1,right ▸ hy.2⟩

#print axioms local_flatten
#print axioms actual_rectangle
end Paper7.GlobalEdge
