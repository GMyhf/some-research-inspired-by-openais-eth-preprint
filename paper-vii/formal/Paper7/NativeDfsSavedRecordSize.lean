import Paper7.NativeDfsFileBounds
import Paper7.NativeDfsCursorEnvelope
/-! A creation stamp contains the bare incidence graph, one probe and
one address. Its polynomial bound is independent of the accumulated
archive. Appending a stamp therefore adds a polynomial number of bits
per ancestor instead of repeatedly raising archive lengths to a power. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory.Creation
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels
open NativeDfsSchedule CircuitLanguages CircuitLanguages.Preparation NativeDfsLeaf

def mass (z:Ticket):ℕ:=z.q.s.E+z.q.s.V+z.q.s.H+z.q.s.scale+z.w+z.visit.ell+z.q.z.B

theorem area (p:Parent):2^p.site.a≤p.site.E:=
  (active_grid p.site.scale p.site.delta p.site.depth p.site.E (by have h:=p.site.large;omega) p.site.active).2.2

theorem packed_ (p:Parent):packets p.site.tag*2^p.site.a≤3*p.site.E:=
  (packed p.site.x p.site.y p.site.scale p.site.delta p.site.depth p.site.pos p.site.large p.site.active p.site.left p.site.right).2.1

theorem packet_limit (p:Parent):packets p.site.tag≤3*p.site.E:=
  (Nat.le_mul_of_pos_right (packets p.site.tag) (Nat.two_pow_pos p.site.a)).trans (packed_ p)

theorem exponent_limit (s:ℕ):PermissionModulusSchedule.degree s≤4*(s+2):=
  Nat.mul_le_mul_left 4 (PermissionModulusSchedule.bounds s).2.2.2

theorem address_bytes (z:Ticket):z.address.length=z.w.size*(z.w-1)*2^(z.q.d.val+1)*packets z.q.s.tag:=
  NativeSourceProduct.exponent_length ..

theorem stamp_length (k data:Word):(Archive.stamp k data).length=(k.length+1)*data.length:=by
  induction data with
  | nil=>simp [Archive.stamp]
  | cons b bs ih=>change ((k++[b])++Archive.stamp k bs).length=_;rw [List.length_append,List.length_append,List.length_singleton,ih,List.length_cons,Nat.mul_add,Nat.mul_one];omega

private theorem datum {v:Ticket→ℕ} (h:∀z,v z≤mass z):Small mass v:=(Small.same mass).of_le h

attribute [local irreducible] NativeGraphLabels.graphTag NativePhysicalSlots.Packing.packets NativePhysicalSlots.Packing.labels PermissionModulusLift.lifted

set_option maxHeartbeats 600000 in
theorem birth:Small mass (fun z=>(Archive.stamp z.key z.record).length):=by
  let E:=fun z:Ticket=>z.q.s.E;let V:=fun z:Ticket=>z.q.s.V;let H:=fun z:Ticket=>z.q.s.H
  let s:=fun z:Ticket=>z.q.s.scale;let w:=fun z:Ticket=>z.w;let ell:=fun z:Ticket=>z.visit.ell
  have e:Small mass E:=datum (by intro z;dsimp [E,mass];omega)
  have v:Small mass V:=datum (by intro z;dsimp [V,mass];omega)
  have h:Small mass H:=datum (by intro z;dsimp [H,mass];omega)
  have scale:Small mass s:=datum (by intro z;dsimp [s,mass];omega)
  have prec:Small mass w:=datum (by intro z;dsimp [w,mass];omega)
  have jets:Small mass ell:=datum (by intro z;dsimp [ell,mass];omega)
  have cap:Small mass (fun z=>2^z.q.s.a):=e.of_le (fun z=>area z.q.z)
  have axes:Small mass (fun z=>z.q.s.a):=cap.of_le (fun z=>Nat.lt_two_pow_self.le)
  have ord:Small mass (fun z=>z.visit.ordinal):=by
    apply ((Small.const mass 1).add (e.mul ((Small.const mass 2).mul cap))).of_le;intro z
    have k:z.visit.ordinal<1+z.q.s.E*(2*2^z.q.s.a-1):=z.visit.within_
    exact k.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) 1)
  have id:Small mass (fun z=>z.q.at_.point.val.val):=by
    apply ((Small.const mass 2).mul cap).of_le;intro z;have k:=ZMod.val_lt z.q.at_.point.val
    exact (show z.q.at_.point.val.val<2^(z.q.s.a+1) from k).le.trans_eq (pow_succ' ..)
  have width:Small mass (fun z=>z.q.z.B):=datum (by intro z;unfold mass;omega)
  have ext:Small mass (fun z=>z.arg.n):=by
    apply ((Small.const mass 4).mul (scale.add (Small.const mass 2))).of_le;intro z
    exact (Nat.sub_le ..).trans (exponent_limit _)
  have pq:Small mass (fun z=>z.arg.source.length):=by
    apply Small.tuple;intro i;fin_cases i
    · exact scale
    · exact prec
    · exact jets
    · exact ord
  have payload:Small mass (fun z=>z.arg.payload.length):=pq.written (Probe.payload.reindex Ticket.arg)
  have geometry:Small mass (fun z=>z.q.z.geometry.length):=by
    apply (e.mul ((v.add h).add (Small.const mass 2))).of_le;intro z
    rw [Parent.geometry,NativeGraphTrial.raw_size]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (Nat.size_le.mpr Nat.lt_two_pow_self) (Nat.size_le.mpr Nat.lt_two_pow_self)) 2)
  have address:Small mass (fun z=>z.address.length):=by
    have n:=prec.of_le (b:=fun z=>z.w.size) (fun _=>Nat.size_le.mpr Nat.lt_two_pow_self)
    have k:=prec.of_le (b:=fun z=>z.w-1) (fun _=>Nat.sub_le ..)
    have r:=cap.of_le (b:=fun z=>2^(z.q.d.val+1)) (fun z=>Nat.pow_le_pow_right (by decide) z.q.d.isLt)
    have m:=((Small.const mass 3).mul e).of_le (b:=fun z=>packets z.q.s.tag)
      (fun z=>packet_limit z.q.z)
    simpa only [address_bytes] using ((n.mul k).mul r).mul m
  have header:Small mass (fun z=>(tuple z.header).length):=by
    apply Small.tuple;intro i;fin_cases i
    · exact e
    · exact v
    · exact h
    · exact axes
    · exact prec
    · exact jets
    · exact ext
    · exact axes.of_le (fun z=>z.q.d.isLt.le)
    · exact prec.of_le (fun _=>Nat.sub_le ..)
    · exact Small.const _ 0
    · exact (Small.const mass 64).of_le (fun z=>z.q.g.isLt.le)
    · exact id
    · exact Small.const _ 0
    · exact Small.const _ 0
  have desc:Small mass (fun z=>z.descriptor.length):=header.pair (geometry.pair (by simpa only [List.length_append] using payload.add address))
  have field:Small mass (fun z=>(Files.tally z.w).length):=by simpa only [Files.tally,List.length_replicate] using prec
  have written:Small mass (fun z=>z.record.length):=by
    change Small mass (fun z=>(Files.pair (Files.tally z.w) z.descriptor).length+1)
    exact (field.pair desc).add (Small.const _ 1)
  simp only [stamp_length,Ticket.key,CircuitEncoding.Code.field_length]
  exact (width.add (Small.const _ 1)).mul written

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.birth
