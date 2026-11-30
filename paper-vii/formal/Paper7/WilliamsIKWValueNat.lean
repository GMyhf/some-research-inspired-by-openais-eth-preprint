import Paper7.WilliamsIKWModProduct
import Paper7.WilliamsIKWDesign

/-! The ordinary tape computes the same multilinear extension as the
abstract field sum, using natural representatives modulo Q throughout. -/
noncomputable section
namespace Paper7.WilliamsIKW.Residues
open FiniteThreshold Extension
open scoped BigOperators
def cubeEnum (m:ℕ):Fin (2^m)≃(Fin m→Bool) where
  toFun i:=digits m i.val
  invFun x:=⟨number x,number_lt x⟩
  left_inv i:=Fin.ext (number_digits m i.val i.isLt)
  right_inv x:=by apply number_injective;exact number_digits m _ (number_lt x)
def scalar (Q:ℕ) (b:Bool) (z:ℕ):ℕ:=if b then z else (Q+1-z)%Q
def valueN (Q:ℕ) (f:Fin (2^m)→Bool) (z:Fin m→ℕ):ℕ:=
  (∑i:Fin (2^m),if f i then (∏j:Fin m,scalar Q (digits m i.val j) (z j))%Q else 0)%Q
theorem cast_mod (Q t:ℕ) [NeZero Q]:((t%Q:ℕ):ZMod Q)=(t:ZMod Q):=by
  rw [←ZMod.val_natCast Q t,ZMod.natCast_zmod_val]
theorem cast_scalar (Q:ℕ) [NeZero Q] (b:Bool) (z:ZMod Q):
    (scalar Q b z.val:ZMod Q)=factor b z:=by
  cases b
  · change (((Q+1-z.val)%Q:ℕ):ZMod Q)=1-z
    rw [cast_mod,Nat.cast_sub (show z.val≤Q+1 by have:=ZMod.val_lt z;omega),Nat.cast_add,
      ZMod.natCast_self,Nat.cast_one,zero_add,ZMod.natCast_zmod_val]
  · exact ZMod.natCast_zmod_val z
theorem extension_eq (Q:ℕ) [NeZero Q] (f:Fin (2^m)→Bool) (z:Fin m→ZMod Q):
    valueN Q f (fun j=>(z j).val)=(value (fun x=>f ((cubeEnum m).symm x)) z).val:=by
  have cast_:((valueN Q f (fun j=>(z j).val)):ZMod Q)=value (fun x=>f ((cubeEnum m).symm x)) z:=by
    unfold valueN value;rw [cast_mod,Nat.cast_sum,←(cubeEnum m).sum_comp]
    apply Finset.sum_congr rfl;intro i _
    dsimp only;rw [Equiv.symm_apply_apply];cases f i
    · simp
    · change (((∏j:Fin m,scalar Q (digits m i.val j) (z j).val)%Q:ℕ):ZMod Q)=∏j:Fin m,factor (digits m i.val j) (z j)
      rw [cast_mod,Nat.cast_prod]
      apply Finset.prod_congr rfl;intro j _;exact cast_scalar .. 
  have bounded:valueN Q f (fun j=>(z j).val)<Q:=Nat.mod_lt _ (NeZero.pos Q)
  exact (ZMod.val_natCast_of_lt bounded).symm.trans (congrArg ZMod.val cast_)
end Paper7.WilliamsIKW.Residues
#print axioms Paper7.WilliamsIKW.Residues.extension_eq
