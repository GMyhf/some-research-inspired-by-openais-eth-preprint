import Paper7.NativePhysicalExponentWords

/-! Run every group, residue and mode loop in the original order.
The same address word is read only at its computed destination; all
leading zeros and every other group's padded field are recorded. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativeMoment NativeSourceProduct NativeOriginalSourceProduct
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Stream
variable {a B E K:ℕ}

theorem mode_rows (l:Lane (Term j)) (s:ModeBank (Term j)) (U:ℕ) (v:Fin j→ℕ) (m:ℤ→Bool) (C H:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g₀:Fin 64)
    (β:Address (symbols z d) d.val K) (h:Located (l.val v) m C e Y X z p d g₀) (source:Modes (s.val v) m C z d β H)
    (groups:64≤U) (modes:K≤U) (residues:2^(d.val+1)≤U) (width_:H≤U):
    text_ U m C (modeRows l s) v=exponentFile H K (2^(d.val+1)) 64 (denseNat β p):=by
  let R:=2^(d.val+1)
  have yr:s.residues.eval v=R:=source.residues;have yk:s.modes.eval v=K:=source.modes
  apply repeatBlocks (.constant 64) _ _ _ _ _ 64 rfl groups
  intro g
  apply repeatBlocks s.residues.up _ _ _ _ _ R ((Term.lifted ..).trans yr) residues
  intro r
  apply repeatBlocks s.modes.up.up _ _ _ _ _ K (by rw [Term.lifted,Term.lifted,yk]) modes
  intro k
  have e₀:denseNat β p g.val r.val k.val=NativeOriginalSourceFactors.dense β p g r k:=by
    have hr:r.val<2^(d.val+1):=r.isLt
    simp only [denseNat,dif_pos g.isLt,dif_pos hr,dif_pos k.isLt];rfl
  rw [e₀]
  exact mode_word l.up.up.up s.up.up.up index.up.up index.up index U _ m C H e Y X z p d g₀ g r k β
    (by rwa [Lane.raised,Lane.raised,Lane.raised]) (by rwa [ModeBank.raised,ModeBank.raised,ModeBank.raised])
    (by rw [Term.lifted,Term.lifted,index_value]) (by rw [Term.lifted,index_value]) (index_value ..) width_
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.mode_rows
