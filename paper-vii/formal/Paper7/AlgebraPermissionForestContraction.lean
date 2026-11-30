import Paper7.AlgebraPermissionUncontract
import Paper7.AlgebraPermissionConnectorOrder

/-! Contract the last compulsory arc of a directed path. The entry stays
at its first vertex and the exit moves to the last. Other compulsory
arcs and all free boundary endpoints are identified explicitly. -/

namespace Paper7.PermissionForestContraction

open Finset Equiv
open CycleCompletion (Spanning)
open scoped Classical

variable {X V : Type} [Fintype X] [DecidableEq X] {T : Finset X} (g : X→X) (a : X)

abbrev Left (b:X) := CycleCompletion.Except b

def rest (b:X) := univ.filter (fun x : Left b => x.val∈T ∧ x.val≠a)

theorem mem (b:X) (x:Left b) : x∈rest (T:=T) a b ↔ x.val∈T ∧ x.val≠a := by simp [rest]

def entryMap (b:X) : Left b ↪ X := Function.Embedding.subtype _
def exitMap (a b:X) : Left b ↪ X := (entryMap b).trans (swap a b).toEmbedding

omit [Fintype X] in
theorem exit_at (b:X) (ne:a≠b) : exitMap a b ⟨a,ne⟩=b := swap_apply_left .. 

omit [Fintype X] in
theorem exit_other (b:X) (x:Left b) (ne:x.val≠a) : exitMap a b x=x.val :=
  swap_apply_of_ne_of_ne ne x.property

theorem size (b:X) (hb:b∉T) (ha:a∈T) : (rest (T:=T) a b).card+1=T.card := by
  have eq : (rest (T:=T) a b).map (entryMap b)=T.erase a := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨((mem a b y).mp hy).2,((mem a b y).mp hy).1⟩
    · intro h
      have n : x≠b := fun eq=>hb (eq ▸ (mem_erase.mp h).2)
      exact mem_map.mpr ⟨⟨x,n⟩,(mem a b _).mpr ⟨(mem_erase.mp h).2,(mem_erase.mp h).1⟩,rfl⟩
  rw [←card_map (f:=entryMap b),eq,card_erase_add_one ha]

variable (inj : Set.InjOn g T) (ha : a∈T)

include inj ha in
theorem skips {b:X} (ga : g a=b) (x : Left b) (h : x∈rest (T:=T) a b) : g x.val≠b := by
  have part := (mem a b x).mp h
  exact fun e=>part.2 (inj part.1 ha (e.trans ga.symm))

def next {b:X} (ga : g a=b) (x : Left b) : Left b :=
  if h : x∈rest (T:=T) a b then ⟨g x.val,skips g a inj ha ga x h⟩ else x

theorem on {b:X} (ga : g a=b) (x : Left b) (h : x∈rest (T:=T) a b) :
    (next g a inj ha ga x).val=g x.val := by simp [next,h]

theorem injective {b:X} (ga : g a=b) :
    Set.InjOn (next g a inj ha ga) (rest (T:=T) a b) := by
  intro x hx y hy eq
  apply Subtype.ext
  apply inj ((mem a b _).mp hx).1 ((mem a b _).mp hy).1
  simpa only [on g a inj ha ga _ hx,on g a inj ha ga _ hy] using congrArg Subtype.val eq

theorem free_exit {b:X} (hb:b∉T) (x:Left b) (h:x∉rest (T:=T) a b) : exitMap a b x∉T := by
  by_cases e:x.val=a
  · simp only [exitMap,entryMap,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype,e,swap_apply_left]
    exact hb
  · rw [exit_other _ _ _ e]
    exact fun inside=>h ((mem _ _ _).mpr ⟨inside,e⟩)

theorem free_entry {b:X} (ga:g a=b) (x:Left b) (h:x∉(rest (T:=T) a b).image (next g a inj ha ga))
    (hb:b∉T) : x.val∉T.image g := by
  intro old
  obtain ⟨y,hy,eq⟩ := mem_image.mp old
  have ne : y≠b := fun e=>hb (e ▸ hy)
  have na : y≠a := fun e=>x.property (eq.symm.trans ((congrArg g e).trans ga))
  let z : Left b := ⟨y,ne⟩
  have hz : z∈rest (T:=T) a b := (mem _ _ _).mpr ⟨hy,na⟩
  exact h (mem_image.mpr ⟨z,hz,Subtype.ext ((on g a inj ha ga z hz).trans eq)⟩)

#print axioms size
#print axioms injective
#print axioms free_exit
#print axioms free_entry

end Paper7.PermissionForestContraction
