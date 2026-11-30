import Paper7.NativeDfsDigitField
import Paper7.NativePhysicalExponentWords

/-! Recover the exact public exponent for every packet, residue and
mode from the live stack. Equal-symbol residues agree with the zeros
in the physical packet format. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Original
open ModeLabels SelectedRows NativePhysicalSlots NativePhysicalSlots.File NativeModeCount Rectangle

theorem public_dense (s:Symbols B 64) (β:Address s d n) (p:Fin B) (r:Tile d) (i:Fin n):
    dense s β (p,r) i=NativePhysicalSlots.exponent s β p r i:=by
  by_cases h:Enabled s (p,r)
  · rw [dense,dif_pos h];unfold NativePhysicalSlots.exponent NativeOriginalSourceFactors.dense
    rw [dif_pos (show Crossing s p (dst s p r) r from ⟨h,rfl⟩)];rfl
  · rw [dense,dif_neg h];unfold NativePhysicalSlots.exponent NativeOriginalSourceFactors.dense
    rw [dif_neg (fun hc=>h hc.1)]

def indexOf (p:Fin B) (r:Tile d) (i:Fin n):Fin ((B*2^(d+1))*n):=finProdFinEquiv (finProdFinEquiv (p,r),i)
theorem index_value (p:Fin B) (r:Tile d) (i:Fin n):(indexOf p r i).val=(p.val*2^(d+1)+r.val)*n+i.val:=by
  simp only [indexOf,finProdFinEquiv,Equiv.coe_fn_mk];ring

theorem number_in_source (s:Symbols B 64) (x:Screened s d n m) (p:Fin B) (r:Tile d) (i:Fin n):
    x.val.val[(indexOf p r i).val]'(by rw [(feasible x.val).1];exact (indexOf p r i).isLt)=
      NativePhysicalSlots.exponent s (address s x.val) p r i:=
  (read_dense s x (p,r) i).symm.trans (public_dense ..)
end Paper7.NativeDfsBudget.Original
#print axioms Paper7.NativeDfsBudget.Original.number_in_source
