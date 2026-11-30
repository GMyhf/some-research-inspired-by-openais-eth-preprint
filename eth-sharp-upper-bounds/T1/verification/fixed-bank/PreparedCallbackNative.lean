import PreparedCallbackFile
import PreparedBankPredicates

namespace SharpETH.Fixed.PreparedBank
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpETH.Fixed.Incidence SharpETH.Fixed.NativeIncidence SharpETH.Fixed.NativeCallbackBank

/-- Variable dimensions are input data, not compilation parameters:
the ordinary machine below is selected after B, before choosing a row bank. -/
structure NativePrepared (B : Nat) where
  L : Nat
  R : Nat
  n : Nat
  raw : Input (L:=L) (R:=R) (n:=n)
  kind : Fin L → RowKind
  small : ∀ i : Fin ((L+n)+(R+n)),
    Paper7.NativeDfsActive.History.arity (leftEnd raw) (rightEnd raw) i.val ≤ B
  nonempty : 0 < (L+n)+(R+n)

def NativePrepared.nv (x : NativePrepared B) : Nat := (x.L+x.n)+(x.R+x.n)
def NativePrepared.shape (x : NativePrepared B) : CallbackShape x.nv :=
  nativeShape x.raw x.kind B x.small
def NativePrepared.signatures (x : NativePrepared B) (j : Fin x.nv) : Signature :=
  degreePredicate (R:=x.R) (n:=x.n) x.kind B j (x.shape.degree j)

theorem native_row_exact_masks (x : NativePrepared B) (i : Fin x.nv) :
    (SharpETH.Fixed.NativeTable.masks (x.signatures i).degree).length =
       2^(x.shape.degree i) := by
  rw [SharpETH.Fixed.NativeTable.masks_length]
  exact congrArg (fun n : Nat => 2^n) (degreePredicate_degree _ _ _ _)

theorem native_row_mask_cap (x : NativePrepared B) (i : Fin x.nv) :
    (SharpETH.Fixed.NativeTable.masks (x.signatures i).degree).length ≤ 2^B := by
  rw [native_row_exact_masks]
  exact Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (x.shape.small i)
theorem actual_native_descriptor_file (B : Nat) :
    Computes
      (fun x : NativePrepared B=>sourceFile x.shape x.signatures x.n)
      (fun x=>descriptor x.shape x.n) := by
  apply actual_descriptor_file B NativePrepared.n NativePrepared.nv NativePrepared.shape
    NativePrepared.signatures (fun _=>rfl) (fun x=>x.nonempty)
  · intro x j
    exact degreePredicate_width _ _ _ _
  · intro x j
    exact degreePredicate_degree _ _ _ _
  · intro x j w hw
    exact degreePredicate_eval _ _ _ _ _ (x.shape.small j) hw

#print axioms native_row_exact_masks
#print axioms native_row_mask_cap
#print axioms actual_native_descriptor_file
end
end SharpETH.Fixed.PreparedBank

