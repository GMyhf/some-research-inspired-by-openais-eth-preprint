import Paper7.NativeDfsExtensionTicket
import Paper7.NativeDfsWindowStorage
/-! An archive grows by one new stamp per descent. Its width is independent
of the contents of its parent's accumulated archive. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Storage
open NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def Ticket.mass (z : Ticket) := Storage.mass z.issued+z.profile.e
private theorem magnitude {v:Ticket→ℕ} (h:∀z,v z≤z.mass):Small Ticket.mass v:=(Small.same Ticket.mass).of_le h

theorem stamp_bound : Small Ticket.mass (fun z=>(Archive.stamp z.issued.key z.record).length) := by
  let root:=Ticket.mass
  obtain ⟨C,k,old⟩:=Storage.birth
  have prior:Small root (fun z=>(Archive.stamp z.issued.key z.issued.record).length):=by
    apply ((Small.same root).polynomial C k).of_le
    intro z
    exact (old z.issued).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right (Storage.mass z.issued) z.profile.e) 1) _))
  have components (z:Ticket):(tuple z.issued.header).length+z.issued.q.z.geometry.length+z.issued.address.length≤
      (Archive.stamp z.issued.key z.issued.record).length:=by
    rw [stamp_length]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
    change _≤(true::Files.pair (tally z.issued.w) (Files.pair (tuple z.issued.header)
      (Files.pair z.issued.q.z.geometry (z.issued.arg.payload++z.issued.address)))).length
    simp only [List.length_cons,Product.pair_size,List.length_append];omega
  have deg:Small root (fun z=>z.profile.e):=magnitude (fun _=>Nat.le_add_left ..)
  have w:Small root (fun z=>z.issued.w):=magnitude (by intro z;unfold Ticket.mass Storage.mass;omega)
  have e:Small root (fun z=>z.issued.q.s.E):=magnitude (by intro z;unfold Ticket.mass Storage.mass;omega)
  have grid:=e.of_le (b:=fun z=>2^z.issued.q.s.a) (fun z=>Storage.area z.issued.q.z)
  have ordinal:Small root (fun z=>z.issued.visit.ordinal):=by
    apply ((Small.const root 1).add (e.mul ((Small.const root 2).mul grid))).of_le
    intro z;let t:=z.issued
    have h:t.visit.ordinal<1+t.q.s.E*(2*2^t.q.s.a-1):=t.visit.within_
    exact h.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) 1)
  have mod_:Small root (fun z=>z.profile.bytes.length):=by simpa only [BinaryProfile.bytes,List.length_ofFn,Fintype.card_fin] using deg
  have probe:Small root (fun z=>z.arg.file.length):=(w.tally_.pair mod_).pair ordinal.tally_
  have coeff:=probe.written (probe_bytes.reindex Ticket.arg)
  have hdr:Small root (fun z=>(tuple z.header).length):=by
    apply Small.tuple;intro i
    apply ((prior.add deg).add (Small.const root 1)).of_le
    intro z;have orig:=Direct.tuple_extent z.issued.header i;have cp:=components z
    have nn : z.profile.e=z.profile.n+1 := rfl
    change z.header i ≤ (Archive.stamp z.issued.key z.issued.record).length+z.profile.e+1
    unfold Ticket.header
    split <;> first | omega | split <;> omega
  have geometry:=prior.of_le (b:=fun z=>z.issued.q.z.geometry.length) (by intro z;change z.issued.q.z.geometry.length≤_;have h:=components z;omega)
  have address:=prior.of_le (b:=fun z=>z.issued.address.length) (by intro z;change z.issued.address.length≤_;have h:=components z;omega)
  have descriptor:Small root (fun z=>z.descriptor.length):=hdr.pair (geometry.pair (by simpa only [List.length_append] using coeff.add address))
  have record_:Small root (fun z=>z.record.length):=(w.tally_.pair descriptor).add (Small.const root 1)
  have key_:Small root (fun z=>z.issued.q.z.B):=magnitude (by intro z;unfold Ticket.mass Storage.mass;omega)
  simp only [stamp_length,NativeDfsActive.Ticket.key,CircuitEncoding.Code.field_length]
  exact (key_.add (Small.const root 1)).mul record_
end Paper7.NativeDfsExtension
