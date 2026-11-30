import Paper7.NativeDfsExtensionValue
import Paper7.NativeDfsVertexExecution

/-! The one vertex routine resolves the actual tag, physically invokes the
birth-width packet or original entry, and returns the fixed integral table's
reduction in all coordinates. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsExtension.Local
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def Access.bytes (v:Access):ℕ:=v.query.word.length+(source v.seen.site).length+(returned v.seen.site).length+
  (metadata v.seen.site).request.length

theorem vertex_device (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(v:Access) (T W:ℕ),
    v.input.valid D d T W→let P:=C*(v.bytes+1)^e
    ∃u≤(v.traffic+1)*P+T,FileCall.Returns Z o (Fields.word v.query.word) (Fields.word v.display) u (P+W):=by
  obtain ⟨R,r,A,a,pack⟩:=Packet.ordinary
  obtain ⟨Z,o,B,b,route⟩:=archived D d R r
  have fee:PolyBound (fun n=>A*(n+1)^a+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro v T W valid
  let n:=v.bytes
  let H:=A*(n+1)^a;let P:=C*(n+1)^e
  let S:=v.query.word.length+(source v.seen.site).length+(returned v.seen.site).length
  have len:(metadata v.seen.site).request.length≤n:=Nat.le_add_left ..
  have short:S≤n:=Nat.le_add_right ..
  have budget:H+B*(n+1)^b≤P:=pay n
  have run:∃t≤(v.traffic+1)*H+T,called D d R r t (H+W) v.seen.site:=by
    cases raw:v.site.site with
    | original=>
      obtain ⟨t,ht,go⟩:=v.original_call raw valid
      have task:v.seen=v.rootLookup raw:=by
        unfold Access.seen;split
        next=>rfl
        next z h=>exact False.elim (History.Site.noConfusion (raw.symm.trans h))
      rw [task]
      exact ⟨t,ht.trans (Nat.le_add_left ..),space_mono go (Nat.le_add_left ..)⟩
    | packet z=>
      let birth:=v.packet z raw
      let cnt:=(birth.create v.site.bs).count
      let m:=birth.frozen v.site.bs v.site.r.node.p (v.site.packet_width z raw)
      have tasks:v.seen=v.packetLookup z raw ∧ v.traffic=cnt:=by
        constructor
        · unfold Access.seen;split
          next h=>exact False.elim (History.Site.noConfusion (h.symm.trans raw))
          next other h=>have same:other=z:=History.Site.packet.inj (h.symm.trans raw);cases same;rfl
        · unfold Access.traffic History.Read.traffic;split
          next h=>exact False.elim (History.Site.noConfusion (h.symm.trans raw))
          next other h=>have same:other=z:=History.Site.packet.inj (h.symm.trans raw);cases same;rfl
      rw [tasks.1,tasks.2]
      have req:m.metadata.request.length≤n:=by rw [tasks.1] at len;exact len
      have lower:A*(m.metadata.request.length+1)^a≤H:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right req 1) _)
      obtain ⟨u,hu,actual⟩:=pack birth v.site.bs (v.site.port_count z raw)
      exact ⟨u,(hu.trans (Nat.mul_le_mul_left (cnt+1) lower)).trans (Nat.le_add_right ..),
        space_mono actual (lower.trans (Nat.le_add_right ..))⟩
  obtain ⟨t,ht,ret⟩:=run
  obtain ⟨u,hu,finish⟩:=route v.seen t (H+W) ret
  rw [v.seen_file,v.seen_value] at finish
  rw [v.seen_file] at hu
  have routeFee:B*(S+1)^b≤B*(n+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right short 1) _)
  have work:=Nat.mul_le_mul_left (v.traffic+1) budget
  rw [Nat.mul_add] at work
  have atLeast:B*(n+1)^b≤(v.traffic+1)*(B*(n+1)^b):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  change u≤B*(S+1)^b+t at hu
  exact ⟨u,by change u≤(v.traffic+1)*P+T;omega,space_mono finish (by change B*(S+1)^b+(H+W)≤P+W;omega)⟩
end Paper7.NativeDfsExtension
