import Paper7.NativePhysicalLaneScan
import Paper7.NativeSourceExponentFile
import Paper7.NativeOriginalSourceProduct

/-! The address input has one binary field per original packet,
residue and mode. The working sixty-four group copies are produced
by testing the destination read from the two physical layer labels. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary NativeMoment ModeLabels SelectedRows NativeOriginalSourceFactors NativeSourceProduct
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
variable {a B E K:ℕ}

def addressValue (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (p r k:ℕ):ℕ:=
  if hp:p<B then if hr:r<2^(d.val+1) then if hk:k<K then exponent (symbols z d) β ⟨p,hp⟩ ⟨r,hr⟩ ⟨k,hk⟩ else 0 else 0 else 0
def addressFile (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (H:ℕ):List Bool:=
  exponentFile H K (2^(d.val+1)) B (addressValue z d β)
def exponentAddr (src H K R p r k:Term j):Term j:=
  ((src.plus (((H.times K).times R).times p)).plus ((H.times K).times r)).plus (H.times k)
theorem addr_eval (src H K R p r k:Term j) (v:Fin j→ℕ):
    (exponentAddr src H K R p r k).eval v=src.eval v+H.eval v*K.eval v*R.eval v*p.eval v+H.eval v*K.eval v*r.eval v+H.eval v*k.eval v:=by
  simp only [exponentAddr,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem mode_field (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (p:Fin B)
    (r:Tile d.val) (k:Fin K) (H off:ℕ) (m:ℤ→Bool) (seen:view m off (addressFile z d β H).length=addressFile z d β H):
    view m (off+H*K*2^(d.val+1)*p.val+H*K*r.val+H*k.val) H=
      (BitStream.low H (exponent (symbols z d) β p r k) []).reverse:=by
  have h:=exponent_field H K (2^(d.val+1)) B (addressValue z d β) off m seen p.val r.val k.val p.isLt r.isLt k.isLt
  simpa only [addressValue,dif_pos p.isLt,dif_pos r.isLt,dif_pos k.isLt] using h

theorem destination (l:Lane (Term j)) (tile group:Term j) (v:Fin j→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g₀ h:Fin 64)
    (located:Located (l.val v) m C e Y X z p d g₀) (r:Tile d.val) (rv:tile.eval v=r.val) (hv:group.eval v=h.val):
    (groupRead true l.grid l.lim l.labels l.a l.packet l.d tile group).holds v m C↔dst (symbols z d) p r=h:=by
  have len:2^(d.val+1)≤2^a:=Nat.pow_le_pow_right (by decide) d.isLt
  let i:Fin (2^a):=⟨r.val,r.isLt.trans_le len⟩
  have room:max (max 64 a) i.val≤l.lim.eval v:=max_le (max_le located.alphabet ((le_max_right ..).trans ((le_max_left ..).trans located.room)))
    (i.isLt.le.trans ((le_max_right ..).trans ((le_max_right ..).trans located.room)))
  exact group_ true l.grid l.lim l.labels l.a l.packet l.d tile group v m C z p d i h located.dyadic
    located.slot located.packet located.layer rv hv room located.labelsRoom located.labels
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.mode_field
#print axioms Paper7.NativePhysicalSlots.File.destination
