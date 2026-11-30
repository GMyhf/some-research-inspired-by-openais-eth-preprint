import Paper7.NativePhysicalExponentSheet
import Paper7.NativePhysicalStreamMap

/-! Emit the actual original mode field at its printed destination,
and an occupied all-zero field at every other group. The address is
computed from the physical packet, residue, and mode numbers. -/
noncomputable section
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativeOriginalSourceFactors NativeMoment NativeSourceProduct
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation Stream
variable {a B E K:ℕ}

structure ModeBank (α:Type) where
  start:α
  width:α
  modes:α
  residues:α
def ModeBank.map (h:α→γ) (s:ModeBank α):ModeBank γ:=⟨h s.start,h s.width,h s.modes,h s.residues⟩
def ModeBank.up (s:ModeBank (Term j)):=s.map Term.up
def ModeBank.val (s:ModeBank (Term j)) (v:Fin j→ℕ):=s.map (Term.eval v)
theorem ModeBank.raised (s:ModeBank (Term j)) (v:Fin j→ℕ) (i:ℕ):s.up.val (extend v i)=s.val v:=by simp only [ModeBank.up,ModeBank.map,ModeBank.val,Term.lifted]

structure Modes (s:ModeBank ℕ) (m:ℤ→Bool) (C:ℕ) (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (H:ℕ):Prop where
  width:s.width=H
  modes:s.modes=K
  residues:s.residues=2^(d.val+1)
  cap:s.start+(addressFile z d β H).length≤C
  source:view m s.start (addressFile z d β H).length=addressFile z d β H

def modeWord (l:Lane (Term j)) (s:ModeBank (Term j)) (g r k:Term j):Plan j:=
  switch (groupRead true l.grid l.lim l.labels l.a l.packet l.d r g)
    (interval (exponentAddr s.start s.width s.modes s.residues l.packet r k) s.width) (many s.width false)
def modeRows (l:Lane (Term j)) (s:ModeBank (Term j)):Plan j:=
  times (.constant 64) (times s.residues.up (times s.modes.up.up (modeWord l.up.up.up s.up.up.up index.up.up index.up index)))

theorem field_room (off H K R B p r k C:ℕ) (hp:p<B) (hr:r<R) (hk:k<K) (room:off+H*K*R*B≤C):
    off+H*K*R*p+H*K*r+H*k+H≤C:=by
  have ko:=Nat.mul_le_mul_left H hk;have ro:=Nat.mul_le_mul_left (H*K) hr;have po:=Nat.mul_le_mul_left (H*K*R) hp
  rw [Nat.mul_succ] at ko ro po;omega
theorem zero_field (H:ℕ):(BitStream.low H 0 []).reverse=List.replicate H false:=by
  rw [UniversalGenerator.low_list];simp

theorem mode_word (l:Lane (Term j)) (s:ModeBank (Term j)) (group tile mode:Term j) (U:ℕ) (v:Fin j→ℕ) (m:ℤ→Bool) (C H:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g₀ g:Fin 64) (r:Tile d.val) (k:Fin K)
    (β:Address (symbols z d) d.val K) (h:Located (l.val v) m C e Y X z p d g₀) (source:Modes (s.val v) m C z d β H)
    (hv:group.eval v=g.val) (rv:tile.eval v=r.val) (kv:mode.eval v=k.val) (limit:H≤U):
    text_ U m C (modeWord l s group tile mode) v=(BitStream.low H (dense β p g r k) []).reverse:=by
  let a₀:=exponentAddr s.start s.width s.modes s.residues l.packet tile mode
  have width_:s.width.eval v=H:=source.width
  have addr_:a₀.eval v=s.start.eval v+H*K*2^(d.val+1)*p.val+H*K*r.val+H*k.val:=by
    have K_:s.modes.eval v=K:=source.modes;have R_:s.residues.eval v=2^(d.val+1):=source.residues
    have pv:l.packet.eval v=p.val:=h.packet
    rw [addr_eval,width_,K_,R_,pv,rv,kv]
  have cap:s.start.eval v+H*K*2^(d.val+1)*B≤C:=by
    have x:=source.cap;simpa only [addressFile,exponent_length,ModeBank.val,ModeBank.map] using x
  have fits:a₀.eval v+s.width.eval v≤C:=by
    rw [addr_,width_];exact field_room _ _ _ _ _ _ _ _ _ p.isLt r.isLt k.isLt cap
  have raw:=mode_field z d β p r k H (s.start.eval v) m source.source
  have dest:=destination l tile group v m C e Y X z p d g₀ g h r rv hv
  rw [modeWord,switch_,dest,original_exponent]
  by_cases ge:dst (symbols z d) p r=g
  · rw [if_pos ge,if_pos ge.symm,interval_ _ _ _ _ _ _ (width_ ▸ limit) fits,addr_,width_];exact raw
  · rw [if_neg ge,if_neg (Ne.symm ge),many_ _ _ _ _ _ _ (width_ ▸ limit),width_,zero_field]

theorem repeatBlocks (n:Term j) (body:Plan (j+1)) (U:ℕ) (v:Fin j→ℕ) (m:ℤ→Bool) (C N:ℕ)
    (real:n.eval v=N) (limit:N≤U) (f:ℕ→List Bool)
    (meaning:∀i:Fin N,text_ U m C body (extend v i.val)=f i.val):text_ U m C (times n body) v=blocks N f:=by
  rw [repeat_ _ _ _ _ _ _ (real ▸ limit),real,blocks];apply List.flatMap_congr;intro j hj
  exact meaning ⟨j,List.mem_range.mp hj⟩

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.mode_word
