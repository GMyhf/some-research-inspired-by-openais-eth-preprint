import Paper7.PrecisionTransportCreatedReads

/-! For an original issued creation ticket the public packet-entry
enumeration has the local exponent O(L log s), using its immutable
creation precision and the printed positive depth. -/
noncomputable section
namespace Paper7.NativeRow.CreationAccess
open NativeDfsActive
theorem posted_digits (a w scale F:ℕ) (win:a≤scale.log2) (cap:w≤F*(scale+1)^4):
    a+1+(w-1).size+1≤(F+8)*(scale.log2+1):=by
  have prec:=Storage.size_small cap
  nlinarith only [prec,win,Nat.zero_le (F*scale.log2),Nat.zero_le scale.log2]
theorem site_exponent (s:NativeDfsNetwork.PacketPorts.ActiveSite):s.a≤s.scale.log2:=by
  let l:=(s.scale/s.delta).log2
  have ex:s.a≤l:=NativePrinted.exponent_bound l s.depth
  apply ex.trans
  have nz:s.scale/s.delta≠0:=by
    intro eq_;have h:=s.large;rw [eq_] at h;exact (by decide:¬6≤(0:ℕ).log2) h
  have ps:= (Nat.pos_of_ne_zero nz).trans_le (Nat.div_le_self s.scale s.delta)
  exact (Nat.le_log2 ps.ne').mpr ((Nat.log2_self_le nz).trans (Nat.div_le_self ..))
theorem local_exponent (v:Visit) {g:OriginalGraph} {C c:ℕ} (issued:Storage.Issued g C c v.birth.z):
    let s:=v.birth.q.s;(v.birth.create v.ports).count≤2^(2^s.a*((Rate.front C c+8)*(g.s.log2+1))):=by
  let s:=v.birth.q.s
  have eq_:s.scale=g.s:=issued.scale
  have win:s.a≤g.s.log2:=(site_exponent s).trans_eq (congrArg Nat.log2 eq_)
  have price:=posted_digits s.a v.birth.z.w g.s (Rate.front C c) win issued.precision
  have move:2^(2^s.a*(s.a+1+(v.birth.z.w-1).size+1))≤2^(2^s.a*((Rate.front C c+8)*(g.s.log2+1))):=
    Nat.pow_le_pow_right (by decide:0<2) (Nat.mul_le_mul_left (2^s.a) price)
  exact (packet_enumeration v).trans move
end Paper7.NativeRow.CreationAccess
#print axioms Paper7.NativeRow.CreationAccess.local_exponent
