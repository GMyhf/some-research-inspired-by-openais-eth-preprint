import Paper7.RootedWalk
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-! Four real vertices per Hamiltonian switch. Every permutation
supported by the six allowed internal arcs and the original connectors
takes one of the two paths in every block. All such choices are spanning. -/

namespace Paper7.HCSwitch

open Equiv Equiv.Perm
open scoped Classical

structure Blocks (B V:Type) where
  port : B×Fin 4 ↪ V
  tour : Equiv.Perm V
  next_in : ∀b (i:Fin 3),tour (port (b,i.castSucc))=port (b,i.succ)
  spanning : tour.IsCycleOn Set.univ

variable {B V:Type} [Fintype B] [DecidableEq B] [DecidableEq V] (S:Blocks B V)

abbrev v (b:B) (i:Fin 4) := S.port (b,i)

def localOrder (b:Bool) : Equiv.Perm (Fin 4) := if b then Equiv.swap 1 2 else Equiv.refl _

def twist (x:B→Bool) : Equiv.Perm V :=
  Equiv.Perm.viaFintypeEmbedding (Equiv.prodCongrRight (fun b=>localOrder (x b))) S.port

omit [DecidableEq B] in
theorem twist_port (x:B→Bool) (b:B) (i:Fin 4) : twist S x (v S b i)=v S b (localOrder (x b) i) :=
  Equiv.Perm.viaFintypeEmbedding_apply_image .. 

def Other (y:V) := ∀b,y≠v S b 0 ∧ y≠v S b 1 ∧ y≠v S b 2

def Fixed (y:V) := ∀b,y≠v S b 1 ∧ y≠v S b 2

omit [DecidableEq B] in
theorem twist_fixed (x:B→Bool) (y:V) (h:Fixed S y) : twist S x y=y := by
  by_cases hy:y∈Set.range S.port
  · obtain ⟨⟨b,i⟩,rfl⟩:=hy
    rw [show twist S x (S.port (b,i))=v S b (localOrder (x b) i) from twist_port ..]
    have h1:i≠1:=fun e=>(h b).1 (congrArg (v S b) e)
    have h2:i≠2:=fun e=>(h b).2 (congrArg (v S b) e)
    cases z:x b <;> simp [localOrder,Equiv.swap_apply_def,h1,h2]
  · exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hy

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem other_output {y:V} (h:Other S y) : Fixed S (S.tour y) := by
  intro b;constructor
  · intro e;exact (h b).1 (S.tour.injective (e.trans (S.next_in b 0).symm))
  · intro e;exact (h b).2.1 (S.tour.injective (e.trans (S.next_in b 1).symm))

def route (x:B→Bool) : Equiv.Perm V:=twist S x*S.tour*(twist S x)⁻¹

omit [DecidableEq B] in
theorem route_spans (x:B→Bool) : (route S x).IsCycleOn Set.univ := by
  simpa [route,Set.image_univ] using S.spanning.conj (g:=twist S x)

omit [DecidableEq B] in
theorem on_twist (x:B→Bool) (y:V) : route S x (twist S x y)=twist S x (S.tour y) := by
  simp [route,Perm.mul_apply]

omit [DecidableEq B] in
theorem path (x:B→Bool) (b:B) (i:Fin 3) :
    route S x (v S b (localOrder (x b) i.castSucc))=v S b (localOrder (x b) i.succ) := by
  rw [←twist_port,on_twist,S.next_in,twist_port]

omit [DecidableEq B] in
theorem connector (x:B→Bool) (y:V) (h:Other S y) : route S x y=S.tour y := by
  have a:=on_twist S x y
  rw [twist_fixed S x y (fun b=>(h b).2),twist_fixed S x _ (other_output S h)] at a
  exact a

def Forward (f:Equiv.Perm V) (b:B) :=
  f (v S b 0)=v S b 1 ∧ f (v S b 1)=v S b 2 ∧ f (v S b 2)=v S b 3
def Backward (f:Equiv.Perm V) (b:B) :=
  f (v S b 0)=v S b 2 ∧ f (v S b 2)=v S b 1 ∧ f (v S b 1)=v S b 3

omit [DecidableEq B] in
theorem local_path (x:B→Bool) (b:B) :
    (if x b then Backward S (route S x) b else Forward S (route S x) b) := by
  obtain h0:=path S x b 0;obtain h1:=path S x b 1;obtain h2:=path S x b 2
  cases e:x b <;> simp only [e] at * 
  · exact ⟨h0,h1,h2⟩
  · exact ⟨h0,h1,h2⟩

structure Shape (f:Equiv.Perm V) : Prop where
  start : ∀b,f (v S b 0)=v S b 1 ∨ f (v S b 0)=v S b 2
  left : ∀b,f (v S b 1)=v S b 2 ∨ f (v S b 1)=v S b 3
  right : ∀b,f (v S b 2)=v S b 3 ∨ f (v S b 2)=v S b 1
  outside : ∀y,Other S y→f y=S.tour y

omit [DecidableEq B] in
theorem route_shape (x:B→Bool) : Shape S (route S x) := by
  have paths (b:B):Forward S (route S x) b ∨ Backward S (route S x) b:=by
    have h:=local_path S x b
    cases e:x b
    · exact Or.inl (by simpa only [e,Bool.false_eq_true,if_false] using h)
    · exact Or.inr (by simpa only [e,if_true] using h)
  exact ⟨fun b=>(paths b).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1),
         fun b=>(paths b).elim (fun h=>Or.inl h.2.1) (fun h=>Or.inr h.2.2),
         fun b=>(paths b).elim (fun h=>Or.inl h.2.2) (fun h=>Or.inr h.2.1),connector S x⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem different (b:B) {i j:Fin 4} (h:i≠j) : v S b i≠v S b j :=
  fun e=>h (congrArg Prod.snd (S.port.injective e))

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem classified (f:Equiv.Perm V) (h:Shape S f) (b:B) :
    Forward S f b ∨ Backward S f b := by
  have i01:=different S b (by decide : (0:Fin 4)≠1)
  have i02:=different S b (by decide : (0:Fin 4)≠2)
  have i12:=different S b (by decide : (1:Fin 4)≠2)
  rcases h.start b with a|a
  · left
    have c:f (v S b 2)=v S b 3:=(h.right b).resolve_right (fun z=>i02 (f.injective (a.trans z.symm)))
    exact ⟨a,(h.left b).resolve_right (fun z=>i12 (f.injective (z.trans c.symm))),c⟩
  · right
    have c:f (v S b 1)=v S b 3:=(h.left b).resolve_left (fun z=>i01 (f.injective (a.trans z.symm)))
    exact ⟨a,(h.right b).resolve_left (fun z=>i12 (f.injective (c.trans z.symm))),c⟩

def choosePath (f:Equiv.Perm V) (b:B) := decide (f (v S b 0)=v S b 2)

omit [DecidableEq B] in
theorem read_route (x:B→Bool) : choosePath S (route S x)=x := by
  funext b
  have h:=local_path S x b
  cases e:x b <;> simp only [e,Bool.false_eq_true,if_false,if_true] at h
  · exact decide_eq_false (fun eq=>different S b (by decide : (1:Fin 4)≠2) (h.1.symm.trans eq))
  · exact decide_eq_true h.1

omit [Fintype B] [DecidableEq B] in
theorem same_path {f g:Equiv.Perm V} (hf:Shape S f) (hg:Shape S g) (code:choosePath S f=choosePath S g) :
    f=g := by
  apply Equiv.ext;intro y
  by_cases out:Other S y
  · exact (hf.outside _ out).trans (hg.outside _ out).symm
  · obtain ⟨b,hb⟩:=Classical.not_forall.mp out
    have eq: (f (v S b 0)=v S b 2) ↔ (g (v S b 0)=v S b 2) :=decide_eq_decide.mp (congrFun code b)
    have paths: (Forward S f b ∧ Forward S g b) ∨ (Backward S f b ∧ Backward S g b) := by
      rcases classified S f hf b with z|z <;> rcases classified S g hg b with u|u
      · exact Or.inl ⟨z,u⟩
      · exact (different S b (by decide : (1:Fin 4)≠2) (z.1.symm.trans (eq.mpr u.1))).elim
      · exact (different S b (by decide : (1:Fin 4)≠2) (u.1.symm.trans (eq.mp z.1))).elim
      · exact Or.inr ⟨z,u⟩
    have atV : y=v S b 0 ∨ y=v S b 1 ∨ y=v S b 2 :=by by_contra! h;exact hb h
    rcases paths with ⟨⟨a,l,r⟩,⟨a',l',r'⟩⟩|⟨⟨a,r,l⟩,⟨a',r',l'⟩⟩ <;>
      rcases atV with rfl|rfl|rfl <;> first | exact a.trans a'.symm | exact l.trans l'.symm | exact r.trans r'.symm

def allRoutes : (B→Bool) ≃ {f:Equiv.Perm V // Shape S f} where
  toFun x:=⟨route S x,route_shape S x⟩
  invFun f:=choosePath S f.val
  left_inv:=read_route S
  right_inv f:=Subtype.ext (same_path S (route_shape _ _) f.property (read_route _ _))

#print axioms route_spans
#print axioms classified
#print axioms allRoutes

end Paper7.HCSwitch
