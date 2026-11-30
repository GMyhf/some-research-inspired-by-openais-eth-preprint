import Paper7.AlgebraPermissionExposedUsed
import Paper7.WordMultiTapeCuboidReadOnly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Every unused declared variable shifts the binary model count by
one actual bit. The shift amount is determined from its individual
flags. The initial empty-clause bit suppresses the whole count. -/
namespace Paper7.PermissionExposedCountShift
open DefinitionalCNF CNFCloning PermissionExposedUsed Finset
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable

def count (flags:ℕ→Bool):ℕ→ℕ
  | 0=>0 | i+1=>count flags i+(flags i).toNat
def value (x:ℕ) (bad:Bool) (flags:ℕ→Bool) (i:ℕ):ℕ:=(if bad then 0 else x)*2^count flags i
def unused (F:CNF (Fin n)) (i:ℕ):Bool:=if h:i<n then decide (⟨i,h⟩∉Set.range (owner F)) else false

theorem count_sum (flags:ℕ→Bool) (n:ℕ):count flags n=∑i:Fin n,(flags i.val).toNat:=by
  induction n with
  | zero=>simp [count]
  | succ n ih=>rw [count,Fin.sum_univ_castSucc];simp only [Fin.coe_castSucc,Fin.val_last,ih]

theorem flags_count (F:CNF (Fin n)):count (unused F) n=Fintype.card (Unused F):=by
  classical
  rw [count_sum,Fintype.card_subtype,Finset.card_filter]
  apply sum_congr rfl;intro i _
  by_cases pre:i∈Set.range (owner F) <;> simp [unused,i.isLt,pre]

theorem initial (x:ℕ) (bad:Bool) (flags:ℕ→Bool):value x bad flags 0=if bad then 0 else x:=by simp [value,count]
theorem follows (x:ℕ) (bad:Bool) (flags:ℕ→Bool) (i:ℕ):
    value x bad flags (i+1)=if flags i then value x bad flags i*2 else value x bad flags i:=by
  cases h:flags i <;> simp [value,count,h,pow_succ,Nat.mul_assoc]
theorem bits (x:ℕ) (bad:Bool) (flags:ℕ→Bool) (i j:ℕ):
    (value x bad flags (i+1)).testBit j=
      if flags i then (if j=0 then false else (value x bad flags i).testBit (j-1)) else (value x bad flags i).testBit j:=by
  rw [follows];cases h:flags i
  · rfl
  · change (_*2).testBit j=_
    rw [show (2:ℕ)=2^1 by decide,Nat.testBit_mul_two_pow]
    by_cases hz:j=0
    · simp [hz]
    · have pos:1≤j:=by omega
      simp [hz,pos]

set_option maxHeartbeats 1200000 in
theorem original (F:CNF (Fin n)):
    value (Fintype.card {z:Used F→Bool // Holds (trimmed F) z}) (decide ([]∈F)) (unused F) n=
      Fintype.card {x:Fin n→Bool // Holds F x}:=by
  rw [value,flags_count]
  by_cases empty:[]∈F
  · rw [if_pos (decide_eq_true empty),Nat.zero_mul]
    symm;apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun x=>Bool.noConfusion (x.property [] empty)⟩
  · rw [if_neg (by simpa only [decide_eq_true_eq] using empty)]
    symm
    calc Fintype.card {x:Fin n→Bool // Holds F x}=Fintype.card (({z:Used F→Bool // Holds (trimmed F) z})×(Unused F→Bool)):=Fintype.card_congr (models F)
         _ = _:=by rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]

#print axioms original
end Paper7.PermissionExposedCountShift
