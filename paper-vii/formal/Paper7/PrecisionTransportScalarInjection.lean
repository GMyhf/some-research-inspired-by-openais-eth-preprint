import Paper7.AlgebraNativeRowPrefixes
import Paper7.FinitePrecisionSmithMixed

/-! The optional low-word implementation of the same nominal row
uses the additive binary left shift on every source coordinate.
The map is lift-independent and injective even at precision zero. -/
noncomputable section
namespace Paper7.NativeRow.LeftShift
open NativeFinite NativeWords FinitePrecision FinitePrecision.SmithDigits TruncatedProbeMenu NativeCauchy
open scoped BigOperators Classical
theorem lower_value (p j:ℕ) (x:FinitePrecision.Word (j+p)):
    (publicShift p j x).val=x.val/2^j:=by
  apply ZMod.val_natCast_of_lt
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  exact x.val_lt.trans_eq (by rw [pow_add,mul_comm])
theorem residue (p j:ℕ) (z:Base):
    embedWord (Nat.le_add_left p j) (TruncatedProbeMenu.reduce p z)=
    TruncatedProbeMenu.reduce (j+p) ((2:Base)^j*z):=by
  let y:=TruncatedProbeMenu.reduce (j+p) ((2:Base)^j*z)
  obtain ⟨divides,answer⟩:=PromisePrecision.scaled_word p j z
  have digit:(TruncatedProbeMenu.reduce p z).val=y.val/2^j:=(congrArg ZMod.val answer.symm).trans (lower_value p j y)
  apply ZMod.val_injective
  rw [embed_digits,Nat.add_sub_cancel,digit,Nat.mul_comm,Nat.div_mul_cancel divides]
variable {A J:Type} [CommRing A] [Algebra Base A] [Fintype J] (b:Module.Basis J Base A)
def inject (p j:ℕ):NativeWords.Word A p→+NativeWords.Word A (j+p) where
  toFun x:=pack b (j+p) (fun i=>embedWord (Nat.le_add_left p j) (coord b p x i))
  map_zero':=by
    apply coord_injective b _;funext i;rw [coord_pack]
    have z (w:ℕ):coord b w 0 i=0:=by
      rw [←map_zero (NativeWords.reduce A w),coord_reduce,map_zero,Finsupp.zero_apply,map_zero]
    rw [z,z,map_zero]
  map_add' x y:=by
    apply coord_injective b _;funext i
    rw [coord_pack,coord_add,coord_add,coord_pack,coord_pack,map_add]
theorem digits (p j:ℕ) (x:NativeWords.Word A p) (i:J):
    (coord b (j+p) (inject b p j x) i).val=2^j*(coord b p x i).val:=by
  change (coord b (j+p) (pack b _ _) i).val=_
  rw [coord_pack,embed_digits,Nat.add_sub_cancel]
theorem injective (p j:ℕ):Function.Injective (inject b p j):=by
  intro x y same;apply coord_injective b p;funext i
  have bit:=congrArg (fun z=>(coord b (j+p) z i).val) same
  dsimp only at bit;rw [digits,digits] at bit
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) bit)
theorem from_source (p j:ℕ) (z:A):
    inject b p j (NativeWords.reduce A p z)=NativeWords.reduce A (j+p) ((2:A)^j*z):=by
  apply coord_injective b _;funext i;change coord b _ (pack b _ _) i=_
  rw [coord_pack,coord_reduce,coord_scaled,residue]
theorem minimal {a u M:ℕ} (i:Index a u M) (κ:Base→+*A) (p:ℕ) (x:A):
    let k:=pole (coefficient M i.1 i.2);let delta:=budget a u M-k
    inject b (p+k) delta (NativeWords.reduce A (p+k) (κ (minimallyScaled i)*x))=
      NativeWords.reduce A (delta+(p+k)) (κ (scaled i)*x):=by
  intro k delta;rw [from_source];apply congrArg (NativeWords.reduce A _)
  rw [scaled_factor,map_mul,map_pow,map_ofNat,mul_assoc]
end Paper7.NativeRow.LeftShift
#print axioms Paper7.NativeRow.LeftShift.injective
#print axioms Paper7.NativeRow.LeftShift.minimal
