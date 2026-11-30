import Paper7.AlgebraPermissionBridgeSplit
import Mathlib.Data.Finset.Sort

/-! Enumerate the labelled vertex pairs and choose an undirected bridge
from the input graph alone. Orient its two vertex classes from the supplied
entry, using the two actual graph components after edge deletion. -/
namespace Paper7.PermissionBridgeFind
open Finset PermissionBridgeReach PermissionBridgeCycles

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)

def pairs (V:Type) [Fintype V] [LinearOrder V] : List (V×V):=
  let xs:= (univ:Finset V).sort (· ≤ ·)
  xs.flatMap (fun x=>xs.map (fun y=>(x,y)))

theorem mem_pairs (i:V×V):i∈pairs V:=by obtain ⟨x,y⟩:=i;simp [pairs]
theorem length_pairs : (pairs V).length=(Fintype.card V)^2 := by simp [pairs,pow_two]

def find (G:Graph V):Option {p:V×V // isBridge G p.1 p.2=true}:=
  match h:(pairs V).find? (fun b=>isBridge G b.1 b.2) with
  | none=>none
  | some e=>some ⟨e,List.find?_some (p:=fun b:V×V=>isBridge G b.1 b.2) h⟩

theorem absent (no:find G=none) (x y:V):isBridge G x y=false:=by
  unfold find at no
  split at no
  next e=>exact Bool.eq_false_iff.mpr (fun yes=>(List.find?_eq_none.mp e (x,y) (mem_pairs _)) yes)
  next _ _=>contradiction

structure Cut (G:Graph V)(a:V) where
  S:Finset V
  u:S
  v:{x:V // x∉S}
  start:a∈S
  crossing:∀x∈S,∀y∉S,shadow G x y=true→x=u.val ∧ y=v.val

omit [Fintype V] [LinearOrder V] in
theorem comm (G:Graph V)(x y:V):shadow G x y=shadow G y x:=Bool.or_comm ..

def orient (a:V)(j k:V)(bridge:isBridge G j k=true):Cut G a:=by
  let T:=side G j k
  have left:j∈T:=root _ _
  have right:k∉T:=((show shadow G j k=true ∧ k∉T from by simpa [isBridge,T] using bridge)).2
  if h:a∈T then
    refine ⟨T,⟨j,left⟩,⟨k,right⟩,h,?_⟩
    intro x hx y hy edge
    exact (cross_pair G j k hx hy edge).resolve_right (fun z=>right (z.1 ▸ hx))
  else
    refine ⟨Tᶜ,⟨k,mem_compl.mpr right⟩,⟨j,fun q=>mem_compl.mp q left⟩,mem_compl.mpr h,?_⟩
    intro x hx y hy edge
    have xx:x∉T:=mem_compl.mp hx
    have yy:y∈T:=by simpa only [mem_compl,not_not] using hy
    have back:=cross_pair G j k yy xx ((comm G x y) ▸ edge)
    have pair:=back.resolve_right (fun z=>right (z.1 ▸ yy))
    exact ⟨pair.2,pair.1⟩

theorem sizes (a:V) (C:Cut G a):Fintype.card C.S+Fintype.card {x:V // x∉C.S}=Fintype.card V := by
  exact (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun x:V=>x∈C.S)))

theorem smaller (a:V)(C:Cut G a):Fintype.card C.S<Fintype.card V ∧ Fintype.card {x:V //x∉C.S}<Fintype.card V:=by
  have total:=sizes G a C
  have l:=Fintype.card_pos_iff.mpr ⟨C.u⟩;have r:=Fintype.card_pos_iff.mpr ⟨C.v⟩;omega

#print axioms absent
#print axioms orient
#print axioms smaller
end Paper7.PermissionBridgeFind
