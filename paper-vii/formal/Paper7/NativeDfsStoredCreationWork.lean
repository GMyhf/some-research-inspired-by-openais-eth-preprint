import Paper7.NativeDfsArchiveBudget
/-! A leaf evaluates every stored packet at its original creation
precision. Its bit-mask enumeration is bounded in the same root fee;
no factor depending on the jet length enters that exponent. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.PacketPorts NativeDfsActive.History
open NativePhysicalSlots.File NativeTiles NativePackets

theorem row_slots {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) (p:Fin B) (g:Fin groups):L.rows p g≤2^a:=by
  have inject:Function.Injective (fun i:Fin (L.rows p g)=>G.rowSlot p (L.rowAt p ⟨g,i⟩)):=by
    intro i j eq;exact eq_of_heq (Sigma.mk.inj_iff.mp ((L.rowAt p).injective (G.row_inj p eq))).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inject

theorem size_small {s w F:ℕ} (h:w≤F*(s+1)^4):(w-1).size≤F+4*(s.log2+1)+1:=by
  have a:F≤2^F:=Nat.lt_two_pow_self.le
  have b:s+1≤2^(s.log2+1):=Nat.lt_log2_self
  have bound:w≤2^(F+4*(s.log2+1)):=by
    calc _≤F*(s+1)^4:=h
         _≤2^F*(2^(s.log2+1))^4:=Nat.mul_le_mul a (Nat.pow_le_pow_left b 4)
         _=_:=by rw [←pow_mul,←pow_add,Nat.mul_comm (s.log2+1)]
  apply Nat.size_le.mpr
  exact ((Nat.sub_le w 1).trans bound).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

set_option exponentiation.threshold 1200 in
theorem short_arithmetic (s:ActiveSite) (w F:ℕ) (fit:w≤F*(s.scale+1)^4):
    let l:=(s.scale/s.delta).log2
    ((2^s.a*(s.a+1+(w-1).size+1):ℕ):ℝ)≤(16*(F+8):ℕ)*Rate.share s.scale l 0:=by
  let l:=(s.scale/s.delta).log2;let k:=s.scale.log2;let S:=s.scale;let grid:=2^s.a
  have pos:0<l:=by have q:=s.large;omega
  have nz:S/s.delta≠0:=by intro h;dsimp only [l] at pos;change (S/s.delta).log2>0 at pos;rw [h] at pos;contradiction
  have sp:0<S:=Nat.zero_lt_of_lt (Nat.zero_lt_of_ne_zero nz) |>.trans_le (Nat.div_le_self ..)
  have ls:l≤k:=(Nat.le_log2 sp.ne').mpr ((Nat.log2_self_le nz).trans (Nat.div_le_self ..))
  have ac:s.a≤k:=(NativePrinted.exponent_bound l s.depth).trans ls
  have size_:=(size_small fit)
  have unit_:s.a+1+(w-1).size+1≤(F+8)*(k+1):=by
    change (w-1).size≤F+4*(k+1)+1 at size_;nlinarith only [size_,ac,Nat.zero_le (F*k),Nat.zero_le k]
  have faces: (grid*64^(2*s.a))^1000≤S:=((active_grid S s.delta s.depth s.E pos s.active).1).trans (Nat.div_le_self ..)
  have se: grid≤grid*64^(2*s.a):=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have square:grid^2≤S:=(Nat.pow_le_pow_left se 2).trans ((Nat.pow_le_pow_right (by dsimp [grid];positivity) (by decide:2≤1000)).trans faces)
  have log4:(k+1)^4≤256*S:=(Rate.absorbs 4 k (by decide)).trans (Nat.mul_le_mul_left 256 (Nat.log2_self_le sp.ne'))
  have mix:grid*(k+1)^2≤16*S:=by
    have prod:=Nat.mul_le_mul square log4
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide:2≠0)).mp
    nlinarith only [prod]
  have sqrt_:Real.sqrt l≤(k:ℝ)+1:=by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have q:(l:ℝ)≤k:=by exact_mod_cast ls
    nlinarith only [q,sq_nonneg (k:ℝ),show (0:ℝ)≤k by positivity]
  have span:=Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_left grid unit_)
  have nbound:grid*(s.a+1+(w-1).size+1)*(k+1)≤16*(F+8)*S:=by
    nlinarith only [span,Nat.mul_le_mul_left (F+8) mix]
  change ((grid*(s.a+1+(w-1).size+1):ℕ):ℝ)≤(16*(F+8):ℕ)*Rate.share S l 0
  rw [Rate.share,pow_zero,mul_one,←mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast pos))]
  exact (mul_le_mul_of_nonneg_left sqrt_ (Nat.cast_nonneg _)).trans (by exact_mod_cast nbound)

def creationFactor (C c:ℕ):=32*(Rate.front C c+8)

theorem creation {g:OriginalGraph} {C c:ℕ} (b:Birth) (seen:Issued g C c b.z) (ports:Word):
    ((b.create ports).count:ℝ)≤(2:ℝ)^((creationFactor C c:ℝ)*CircuitBlocks.fee g.s g.delta):=by
  let z:=b.z;let d:=b.create ports;let s:=z.q.s
  have rw_:d.req.tile.rows d.p d.g≤2^s.a:=row_slots d.req.tile d.p d.g
  have small:PacketCount.bits d.d.val d.K≤s.a+1+(z.w-1).size+1:=by
    unfold PacketCount.bits;apply Nat.add_le_add_right;apply Nat.add_le_add_right;exact Nat.add_le_add_right z.q.d.isLt.le 1
  have cap:z.w≤Rate.front C c*(s.scale+1)^4:=by rw [show s.scale=g.s from seen.scale];exact seen.precision
  have cost:((d.req.tile.rows d.p d.g*PacketCount.bits d.d.val d.K:ℕ):ℝ)≤
      (16*(Rate.front C c+8):ℕ)*Rate.share s.scale (s.scale/s.delta).log2 0:=
    (Nat.cast_le.mpr (Nat.mul_le_mul rw_ small)).trans (short_arithmetic s z.w _ cap)
  have ps:0<s.scale:=s.pos.trans_le (consistent z.q.z)
  have lg:0<(s.scale/s.delta).log2:=by have h:=s.large;omega
  have fee:=Rate.root_fee ps s.pos lg
  change ((2^(d.req.tile.rows d.p d.g*PacketCount.bits d.d.val d.K):ℕ):ℝ)≤_
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [←seen.scale,←seen.degree]
  apply cost.trans
  unfold creationFactor;push_cast
  nlinarith only [mul_le_mul_of_nonneg_left fee (show 0≤16*((Rate.front C c:ℝ)+8) by positivity)]

theorem traffic {C c A e:ℕ} (a:Leaf) (seen:Logged C c A e a):
    (a.traffic:ℝ)≤(2:ℝ)^((creationFactor C c:ℝ)*CircuitBlocks.fee a.h.g.s a.h.g.delta):=by
  classical
  let v:=(2:ℝ)^((creationFactor C c:ℝ)*CircuitBlocks.fee a.h.g.s a.h.g.delta)
  have pos:0≤v:=by dsimp only [v];positivity
  have h:a.traffic≤⌊v⌋₊:=by
    apply Finset.sup_le;intro σ _;apply Finset.sup_le;intro i _
    let r:=a.read σ i
    change r.traffic≤_
    unfold Read.traffic
    split
    next _=>exact Nat.zero_le _
    next z h=>apply Nat.le_floor;exact creation (r.packet z h) (seen.stored r.o.1 z h) _
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le pos)

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.traffic
