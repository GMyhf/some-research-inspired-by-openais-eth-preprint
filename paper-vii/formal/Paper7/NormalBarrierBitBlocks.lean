import Paper7.NormalBarrierCodes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Actual consecutive witness groups, with bounded physical copy/state
ports and a uniform linear bound on the number of added bit wires. -/

namespace Paper7.NormalBarrier.StatePath
open scoped BigOperators

def groups (w b:ℕ) := w/b+1

def block {w b:ℕ} (i:Fin w) : Fin (groups w b) :=
  ⟨i.val/b,Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

def members {w b:ℕ} (j:Fin (groups w b)) := Finset.univ.filter (fun i:Fin w => block i=j)

theorem block_size {w b:ℕ} (pos:0<b) (j:Fin (groups w b)) : (members j).card≤b := by
  let f (i:members j) : Fin b := ⟨i.val.val%b,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i k same
    have a := congrArg Fin.val ((Finset.mem_filter.mp i.property).2.trans (Finset.mem_filter.mp k.property).2.symm)
    have r := congrArg Fin.val same
    have di := Nat.div_add_mod i.val.val b
    have dk := Nat.div_add_mod k.val.val b
    change i.val.val/b=k.val.val/b at a
    change i.val.val%b=k.val.val%b at r
    rw [a,r] at di
    exact Subtype.ext (Fin.ext (di.symm.trans dk))
  simpa using Fintype.card_le_of_injective f inj

def multiplier {K:Type*} [CommMonoid K] {w b:ℕ} (z:Fin w→K) (x:Fin w→Bool) (j:Fin (groups w b)) : K :=
  ∏i∈members j,if x i then z i else 1

theorem groups_product {K:Type*} [CommMonoid K] {w b:ℕ} (z:Fin w→K) (x:Fin w→Bool) :
    (List.ofFn (multiplier (b := b) z x)).prod=∏i:Fin w,if x i then z i else 1 := by
  rw [List.prod_ofFn]
  exact Finset.prod_fiberwise_of_maps_to (g := @block w b) (fun _ _ => Finset.mem_univ _ ) _

theorem wire_count (w b:ℕ) : 2*w+(groups w b+1)*b≤3*w+2*b := by
  have bound := Nat.div_mul_le_self w b
  unfold groups; nlinarith

theorem site_degree {w b:ℕ} (pos:0<b) (j:Fin (groups w b)) :
    (members j).card+2*b≤3*b := by have := block_size pos j; omega

end Paper7.NormalBarrier.StatePath

#print axioms Paper7.NormalBarrier.StatePath.groups_product
#print axioms Paper7.NormalBarrier.StatePath.wire_count
