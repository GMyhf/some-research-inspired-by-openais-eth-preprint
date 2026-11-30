import Paper7.AlgebraPermissionCoreOrbit
import Paper7.AlgebraPermissionReservedForest

/-! Join the path forest of compulsory outer arcs to one contiguous
arena path, retaining the exact first and last vertices of the arena. -/
namespace Paper7.PermissionArenaForest

open Finset CycleCompletion HamiltonianClock
open scoped Classical

variable {V:Type} [DecidableEq V]
  (T:Finset V) (g:V→V) (rank:V→ℕ) (R:Finset V) (a d:R) (p:Spanning R)

def mask := T∪(R.erase d.val)
noncomputable def next (x:V) := if h:x∈R then (p.val ⟨x,h⟩).val else g x
noncomputable def index (x:V) := if h:x∈R then position p.val a p.property ⟨x,h⟩ else rank x

variable (disjoint_:∀x∈T,x∉R ∧ g x∉R)

include disjoint_ in
theorem saved (x:V) (h:x∈T) : next g R p x=g x := dif_neg (disjoint_ x h).1

theorem spine (x:R) : next g R p x.val=(p.val x).val := dif_pos x.property

include disjoint_ in
theorem injective (inj:Set.InjOn g T) : Set.InjOn (next g R p) (mask T R d) := by
  intro x hx y hy eq
  rcases mem_union.mp hx with xold|xnew <;> rcases mem_union.mp hy with yold|ynew
  · rw [saved T g R p disjoint_ _ xold,saved T g R p disjoint_ _ yold] at eq
    exact inj xold yold eq
  · let t:R:=⟨y,(mem_erase.mp ynew).2⟩
    change next g R p x=next g R p t.val at eq
    rw [saved T g R p disjoint_ _ xold,spine] at eq
    exact ((disjoint_ x xold).2 (eq.symm ▸ (p.val t).property)).elim
  · let t:R:=⟨x,(mem_erase.mp xnew).2⟩
    change next g R p t.val=next g R p y at eq
    rw [spine,saved T g R p disjoint_ _ yold] at eq
    exact ((disjoint_ y yold).2 (eq ▸ (p.val t).property)).elim
  · let i:R:=⟨x,(mem_erase.mp xnew).2⟩
    let j:R:=⟨y,(mem_erase.mp ynew).2⟩
    change next g R p i.val=next g R p j.val at eq
    rw [spine,spine] at eq
    exact congrArg Subtype.val (p.val.injective (Subtype.ext eq))

include disjoint_ in
theorem ascending (old:∀x∈T,rank x<rank (g x)) (close:p.val d=a) (x:V) (hx:x∈mask T R d) :
    index rank R a p x < index rank R a p (next g R p x) := by
  rcases mem_union.mp hx with h|h
  · rw [saved T g R p disjoint_ _ h]
    simp only [index,dif_neg (disjoint_ x h).1,dif_neg (disjoint_ x h).2]
    exact old x h
  · let i:R:=⟨x,(mem_erase.mp h).2⟩
    have n:p.val i≠a:=fun e=>(mem_erase.mp h).1 (congrArg Subtype.val (p.val.injective (e.trans close.symm)))
    change index rank R a p i.val < index rank R a p (next g R p i.val)
    rw [spine]
    simp only [index,dif_pos i.property,dif_pos (p.val i).property]
    change position p.val a p.property i<position p.val a p.property (p.val i)
    rw [(position_legal p.val a p.property).2 i n]
    omega

include disjoint_ in
theorem covers : T.image g⊆(mask T R d).image (next g R p) := by
  intro x hx
  obtain ⟨v,h,rfl⟩:=mem_image.mp hx
  exact mem_image.mpr ⟨v,mem_union_left _ h,saved T g R p disjoint_ _ h⟩

theorem amount : (mask T R d).card≤T.card+R.card :=
  (card_union_le ..).trans (Nat.add_le_add_left (card_le_card (erase_subset ..)) _)

#print axioms injective
#print axioms ascending
#print axioms covers
end Paper7.PermissionArenaForest
