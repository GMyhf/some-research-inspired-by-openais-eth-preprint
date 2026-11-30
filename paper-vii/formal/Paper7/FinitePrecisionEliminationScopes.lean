import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic

/-! The actual fill graph of a supplied Boolean elimination order.
Coordinates are indexed by their position in the order and the first
coordinate is eliminated at every step. -/

namespace Paper7.FactorElimination

open Finset
open scoped BigOperators

structure Scopes (m:ℕ) where
  Label:Type
  finite:Fintype Label
  vars:Label→Finset (Fin m)

attribute [instance] Scopes.finite

variable {m:ℕ} (s:Scopes (m+1))

abbrev Hit := {f:s.Label // (0:Fin (m+1))∈s.vars f}
abbrev Keep := {f:s.Label // (0:Fin (m+1))∉s.vars f}

def tail (v:Finset (Fin (m+1))) : Finset (Fin m) := univ.filter (fun i=>i.succ∈v)

@[simp] theorem mem_tail (v:Finset (Fin (m+1))) (i:Fin m) : i∈tail v ↔ i.succ∈v := by simp [tail]

def bag : Finset (Fin m) := univ.biUnion (fun f:Hit s=>tail (s.vars f.val))

@[simp] theorem mem_bag (i:Fin m) : i∈bag s ↔ ∃f:Hit s,i.succ∈s.vars f.val := by simp [bag]

def next : Scopes m where
  Label:=Option (Keep s)
  finite:=inferInstance
  vars:=fun f=>f.elim (bag s) (fun f=>tail (s.vars f.val))

def width : {m:ℕ}→Scopes m→ℕ
  | 0,_=>0
  | _+1,s=>max (bag s).card (width (next s))

def Adj {k:ℕ} (s:Scopes k) (i j:Fin k) : Prop :=
  i≠j ∧ ∃f:s.Label,i∈s.vars f ∧ j∈s.vars f

theorem bag_neighbors (i:Fin m) : i∈bag s ↔ Adj s 0 i.succ := by
  rw [mem_bag]
  constructor
  · rintro ⟨f,h⟩;exact ⟨(Fin.succ_ne_zero _).symm,⟨f.val,f.property,h⟩⟩
  · rintro ⟨_,f,h0,hi⟩;exact ⟨⟨f,h0⟩,hi⟩

theorem fill_graph (i j:Fin m) :
    Adj (next s) i j ↔ Adj s i.succ j.succ ∨ (i≠j ∧ Adj s 0 i.succ ∧ Adj s 0 j.succ) := by
  constructor
  · rintro ⟨ne,f,hi,hj⟩
    cases f with
    | none=>exact Or.inr ⟨ne,(bag_neighbors s _).mp hi,(bag_neighbors s _).mp hj⟩
    | some f=>exact Or.inl ⟨fun eq=>ne (Fin.succ_injective _ eq),f.val,(mem_tail ..).mp hi,(mem_tail ..).mp hj⟩
  · rintro (⟨ne,f,hi,hj⟩|⟨ne,hi,hj⟩)
    · have neq:i≠j:=fun eq=>ne (congrArg Fin.succ eq)
      by_cases hit:0∈s.vars f
      · exact ⟨neq,none,(mem_bag s _).mpr ⟨⟨f,hit⟩,hi⟩,(mem_bag s _).mpr ⟨⟨f,hit⟩,hj⟩⟩
      · exact ⟨neq,some ⟨f,hit⟩,(mem_tail ..).mpr hi,(mem_tail ..).mpr hj⟩
    · exact ⟨ne,none,(bag_neighbors s _).mpr hi,(bag_neighbors s _).mpr hj⟩

theorem consumed : Fintype.card (next s).Label+Fintype.card (Hit s)=Fintype.card s.Label+1 := by
  classical
  change Fintype.card (Option (Keep s))+_=_
  have eq:=Fintype.card_subtype_compl (fun f:s.Label=>0∈s.vars f)
  have le:=Fintype.card_subtype_le (fun f:s.Label=>0∈s.vars f)
  change Fintype.card (Hit s)≤Fintype.card s.Label at le
  simp only [Fintype.card_option]
  change Fintype.card (Keep s)=Fintype.card s.Label-Fintype.card (Hit s) at eq
  omega

def tail_equiv (v:Finset (Fin (m+1))) (hz:0∉v) :
    (v:Type) ≃ (tail v:Type) where
  toFun i:=⟨i.val.pred (fun h=>hz (h ▸ i.property)),(mem_tail ..).mpr (by simp)⟩
  invFun i:=⟨i.val.succ,(mem_tail ..).mp i.property⟩
  left_inv i:=Subtype.ext (Fin.succ_pred i.val (fun h=>hz (h ▸ i.property)))
  right_inv i:=Subtype.ext (Fin.pred_succ (h:=Fin.succ_ne_zero _) i.val)

theorem tail_card (v:Finset (Fin (m+1))) :
    v.card=(tail v).card+(if (0:Fin (m+1))∈v then 1 else 0) := by
  classical
  have e:tail (v.erase 0)=tail v:=by ext i;simp [Fin.succ_ne_zero]
  have c:=Fintype.card_congr (tail_equiv (v.erase 0) (by simp))
  simp only [Fintype.card_coe,e] at c
  by_cases h:0∈v
  · rw [if_pos h,←c,card_erase_add_one h]
  · rw [if_neg h,add_zero,←c,erase_eq_of_notMem h]

/-- Original source tables also fit the given induced width, including
isolated constant factors on an empty elimination order. -/
theorem original_scope : {m:ℕ}→(s:Scopes m)→(f:s.Label)→(s.vars f).card≤width s+1
  | 0,s,f=>by
    have hi:=Finset.card_le_univ (s.vars f)
    simp only [Fintype.card_fin] at hi
    omega
  | m+1,s,f=>by
    rw [tail_card,width]
    by_cases h:(0:Fin (m+1))∈s.vars f
    · rw [if_pos h]
      have sub:tail (s.vars f)⊆bag s:=by
        intro j hj;exact (mem_bag s j).mpr ⟨⟨f,h⟩,(mem_tail ..).mp hj⟩
      exact Nat.add_le_add_right ((card_le_card sub).trans (le_max_left _ _)) _
    · rw [if_neg h,add_zero]
      have ih:=original_scope (next s) (some ⟨f,h⟩)
      exact ih.trans (Nat.add_le_add_right (le_max_right _ _) _)

#print axioms fill_graph
#print axioms consumed
#print axioms original_scope

end Paper7.FactorElimination
