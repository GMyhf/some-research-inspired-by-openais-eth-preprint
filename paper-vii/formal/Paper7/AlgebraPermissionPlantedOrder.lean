import Paper7.AlgebraPermissionCoreOrbit

/-! Explicit spanning order for the entry, all vertices of an arbitrary
endpoint path, all trailer vertices, and the exit. -/
namespace Paper7.PermissionPlantedOrder

open CycleCompletion HamiltonianClock
open scoped Classical

abbrev Node (X U:Type):=Bool⊕(X⊕U)
abbrev entry {X U:Type}:Node X U:=.inl false
abbrev exit {X U:Type}:Node X U:=.inl true
abbrev core {X U:Type}(x:X):Node X U:=.inr (.inl x)
abbrev trail {X U:Type}(u:U):Node X U:=.inr (.inr u)

variable {X U:Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
  (p:Spanning X) (s t:X) (h:Spanning U) (y:U)

def next : Node X U→Node X U
  | .inl false=>core s | .inl true=>entry
  | .inr (.inl x)=>if x=t then trail (h.val y) else core (p.val x)
  | .inr (.inr j)=>if j=y then exit else trail (h.val j)

def prev : Node X U→Node X U
  | .inl false=>exit | .inl true=>trail y
  | .inr (.inl x)=>if x=s then entry else core (p.val.symm x)
  | .inr (.inr j)=>if j=h.val y then core t else trail (h.val.symm j)

variable (close:p.val t=s)

def perm : Equiv.Perm (Node X U) where
  toFun:=next p s t h y
  invFun:=prev p s t h y
  left_inv:=by
    rintro (b|(x|j))
    · cases b <;> simp [next,prev]
    · by_cases eq:x=t
      · simp [next,prev,eq]
      · have ne:p.val x≠s:=fun a=>eq (p.val.injective (a.trans close.symm))
        simp [next,prev,eq,ne]
    · by_cases eq:j=y <;> simp [next,prev,eq]
  right_inv:=by
    rintro (b|(x|j))
    · cases b <;> simp [next,prev]
    · by_cases eq:x=s
      · simp [next,prev,eq]
      · have ne:p.val.symm x≠t:=fun a=>eq ((p.val.apply_symm_apply x).symm.trans ((congrArg p.val a).trans close))
        simp [next,prev,eq,ne]
    · by_cases eq:j=h.val y
      · simp [next,prev,eq]
      · have ne:h.val.symm j≠y:=fun a=>eq ((h.val.apply_symm_apply j).symm.trans (congrArg h.val a))
        simp [next,prev,eq,ne]

noncomputable def clock : Node X U→ℕ
  | .inl false=>0 | .inl true=>1+Fintype.card X+Fintype.card U
  | .inr (.inl x)=>1+position p.val s p.property x
  | .inr (.inr j)=>1+Fintype.card X+position h.val (h.val y) h.property j

theorem clock_legal : Legal (perm p s t h y close) entry (clock p s h y) := by
  refine ⟨rfl,?_⟩
  rintro (b|(x|j)) ne
  · cases b
    · change 1+position p.val s p.property s=0+1
      rw [(position_legal p.val s p.property).1]
    · exact (ne rfl).elim
  · by_cases eq:x=t
    · subst x
      change clock p s h y (next p s t h y (core t))=_
      simp [next,clock,(position_legal h.val (h.val y) h.property).1]
      have cap:=PermissionCoreOrbit.last p s t close
      omega
    · have no:p.val x≠s:=fun a=>eq (p.val.injective (a.trans close.symm))
      change clock p s h y (next p s t h y (core x))=_
      simp only [next,if_neg eq,clock,(position_legal p.val s p.property).2 x no]
      omega
  · by_cases eq:j=y
    · subst j
      change clock p s h y (next p s t h y (trail y))=_
      simp [next,clock]
      have cap:=PermissionCoreOrbit.last h (h.val y) y rfl
      omega
    · have no:h.val j≠h.val y:=fun eq'=>eq (h.val.injective eq')
      change clock p s h y (next p s t h y (trail j))=_
      simp only [next,if_neg eq,clock,(position_legal h.val (h.val y) h.property).2 j no]
      omega

theorem spans : (perm p s t h y close).IsCycleOn Set.univ :=
  HamiltonianClock.spanning _ _ _ (clock_legal p s t h y close)

noncomputable def order : Spanning (Node X U):=⟨perm p s t h y close,spans p s t h y close⟩

#print axioms perm
#print axioms spans
end Paper7.PermissionPlantedOrder
