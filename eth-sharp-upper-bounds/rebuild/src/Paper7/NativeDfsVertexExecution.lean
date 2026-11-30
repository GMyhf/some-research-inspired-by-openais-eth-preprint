import Paper7.NativeDfsOriginValue
/-! One fixed ordinary vertex machine handles every generation of
the computation. Only original roots use the supplied entry device;
created vertices execute the fixed sealed packet evaluator with its
actual enumeration factor. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Read.seen (v:Read):Lookup:=match raw:v.site with
  | .original=>v.rootLookup raw
  | .packet z=>v.packetLookup z raw
def Read.traffic (v:Read):ℕ:=match raw:v.site with
  | .original=>0
  | .packet z=>((v.packet z raw).create v.bs).count

theorem Read.seen_source (v:Read):v.seen.source=v.q.word:=by
  unfold seen
  split <;> exact address_file v.r v.history v.spin v.vertex
theorem Read.seen_result (v:Read):result v.seen.site=v.display:=by
  unfold seen
  split
  next raw=>exact v.root_value raw
  next z raw=>exact v.packet_value z raw

def Read.bytes (v:Read):ℕ:=v.q.word.length+(source v.seen.site).length+(returned v.seen.site).length+
  (metadata v.seen.site).request.length

theorem vertex_device (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(v:Read) (T W:ℕ),
    v.h.valid D d T W→let P:=C*(v.bytes+1)^e
    ∃u≤(v.traffic+1)*P+T,FileCall.Returns Z o (Fields.word v.q.word) (Fields.word v.display) u (P+W):=by
  obtain ⟨R,r,A,a,pack⟩:=Birth.ordinary
  obtain ⟨Z,o,B,b,route⟩:=archived D d R r
  have fee:PolyBound (fun n=>A*(n+1)^a+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro v T W valid
  let n:=v.bytes
  let H:=A*(n+1)^a;let P:=C*(n+1)^e
  let S:=v.q.word.length+(source v.seen.site).length+(returned v.seen.site).length
  have len:(metadata v.seen.site).request.length≤n:=Nat.le_add_left ..
  have short:S≤n:=Nat.le_add_right ..
  have budget:H+B*(n+1)^b≤P:=pay n
  have run:∃t≤(v.traffic+1)*H+T,called D d R r t (H+W) v.seen.site:=by
    cases raw:v.site with
    | original=>
      obtain ⟨t,ht,go⟩:=v.original_run raw valid
      have task:v.seen=v.rootLookup raw:=by
        unfold Read.seen;split
        next=>rfl
        next z h=>exact False.elim (Site.noConfusion (raw.symm.trans h))
      rw [task]
      exact ⟨t,ht.trans (Nat.le_add_left ..),space_mono go (Nat.le_add_left ..)⟩
    | packet z=>
      let birth:=v.packet z raw
      let cnt:=(birth.create v.bs).count
      let m:=birth.meta v.bs v.r.node.p (v.packet_width z raw)
      have tasks:v.seen=v.packetLookup z raw ∧ v.traffic=cnt:=by
        constructor
        · unfold Read.seen;split
          next h=>exact False.elim (Site.noConfusion (h.symm.trans raw))
          next other h=>have same:other=z:=Site.packet.inj (h.symm.trans raw);cases same;rfl
        · unfold Read.traffic;split
          next h=>exact False.elim (Site.noConfusion (h.symm.trans raw))
          next other h=>have same:other=z:=Site.packet.inj (h.symm.trans raw);cases same;rfl
      rw [tasks.1,tasks.2]
      have req:m.metadata.request.length≤n:=by rw [tasks.1] at len;exact len
      have lower:A*(m.metadata.request.length+1)^a≤H:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right req 1) _)
      obtain ⟨u,hu,actual⟩:=pack birth v.bs v.r.node.p (v.packet_width z raw) (v.port_count z raw)
      exact ⟨u,(hu.trans (Nat.mul_le_mul_left (cnt+1) lower)).trans (Nat.le_add_right ..),
        space_mono actual (lower.trans (Nat.le_add_right ..))⟩
  obtain ⟨t,ht,ret⟩:=run
  obtain ⟨u,hu,finish⟩:=route v.seen t (H+W) ret
  rw [v.seen_source,v.seen_result] at finish
  rw [v.seen_source] at hu
  have routeFee:B*(S+1)^b≤B*(n+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right short 1) _)
  have work:=Nat.mul_le_mul_left (v.traffic+1) budget
  rw [Nat.mul_add] at work
  have atLeast:B*(n+1)^b≤(v.traffic+1)*(B*(n+1)^b):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  change u≤B*(S+1)^b+t at hu
  exact ⟨u,by change u≤(v.traffic+1)*P+T;omega,space_mono finish (by change B*(S+1)^b+(H+W)≤P+W;omega)⟩
end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.vertex_device
