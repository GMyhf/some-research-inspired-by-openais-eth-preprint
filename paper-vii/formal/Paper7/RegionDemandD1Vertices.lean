import Paper7.RegionDemandD1Packet
/-! The archive physically selects an original tensor or its immutable
created packet. An original tensor suspends on exactly its original
creation width and ordered port word; a packet performs its own work. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend

def Entries (R:Routine) (idx M W F height:ℕ) (h:Direct.Problem):Prop:=
  ∀(σ:Fin h.g.E→Bool) (i:Fin (h.g.V+h.g.H)),let bits:=(Query.mk h.geom σ i).ports
    Run R M W F height (enter idx (h.ask i bits)) (PermissionCoordinateInput.words h.g.p h.g.ell (h.entry i bits))

theorem original_at {R:Routine} {idx M W F height:ℕ} (v:Read) (raw:v.site=.original)
    (ok:Entries R idx M W F height v.h):Run R M W F height
    (enter idx (v.rootJob raw).metadata.request) (v.rootJob raw).answer:=by
  obtain ⟨σ,same⟩:=v.original_spin raw
  have r:=ok σ (v.rootID raw);dsimp only at r;rw [same] at r;exact r

structure Vertices (ops:Fin n→Routine) (entry root packet external:Fin n) where
  index_:Emitter Lookup.source (fun v=>Event.advance (enter (if kind v.site then packet else root) (LocalCall.source v.site)))
  indexOut:ops entry=index_.routine
  root_:CallSite (fun a:RootEntry=>a.metadata.file false) (fun a=>a.metadata.request) RootEntry.answer
    (fun a=>Event.complete a.result) external root
  rootOut:ops root=root_.routine
  packet_:PacketRoutine
  packetOut:ops packet=packet_.routine

theorem Vertices.measured {ops:Fin n→Routine} {i root packet ext:Fin n} (vtx:Vertices ops i root packet ext) (m:Table ops):
    ∃A e:ℕ,∀(v:Read) (M W F height:ℕ),let P:=A*(v.bytes+v.display.length+1)^e
    P≤M→P≤W→Entries m.routine ext M W F height v.h→Run m.routine M W ((v.traffic+1)*P+F) (height+1)
      (enter i v.q.word) v.display:=by
  obtain ⟨B,b,route⟩:=local_bound m i vtx.index_ vtx.indexOut
  obtain ⟨H,h,packetRun⟩:=vtx.packet_.paid m packet vtx.packetOut
  let L:=fun d=>16*(2*n+d+2)
  let fee:=fun d=>cost m.A m.e vtx.root_.A vtx.root_.e (L d)
  have poly:PolyBound (fun d=>B*(d+1)^b+L d+2*fee d+H*(d+1)^h):=by
    dsimp only [L,fee,cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,total⟩:=poly;refine ⟨A,e,?_⟩;intro v M W F height;dsimp only;intro frame space_ valid
  let d:=v.bytes+v.display.length;let P:=A*(d+1)^e;let J:=B*(d+1)^b;let G:=H*(d+1)^h;let S:=fee d
  have paid:J+L d+2*S+G≤P:=total d
  have bytes:P≤M:=frame;have workspace:P≤W:=space_
  have recv:v.seen.source.length≤d:=by rw [v.seen_source];dsimp only [d,Read.bytes];omega
  have over:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right recv 1) b)
  have raw:=route v.seen M W (over.trans (show J≤M by omega)) (over.trans (show J≤W by omega))
  have one:=raw.weaken (show B*(v.seen.source.length+1)^b≤J from over)
  rw [v.seen_source] at one
  have where_:v.q.word.length+(source v.seen.site).length+(returned v.seen.site).length+
      (metadata v.seen.site).request.length+v.display.length=d:=rfl
  cases found:v.site with
  | original=>
    have hs:v.seen=v.rootLookup found:=by
      unfold Read.seen;split
      next=>rfl
      next z f=>exact False.elim (Site.noConfusion (found.symm.trans f))
    rw [hs] at one where_
    let a:=v.rootJob found
    have value:a.result=v.display:=v.root_value found
    change One m.routine M W J _ (.advance (enter root (a.metadata.file false))) at one
    change v.q.word.length+(a.metadata.file false).length+a.answer.length+a.metadata.request.length+v.display.length=d at where_
    have fit:extent ext root (a.metadata.file false) a.metadata.request a.answer (.complete a.result)≤L d:=by
      apply (extent_le ..).trans;have ei:=ext.isLt;have ri:=root.isLt
      dsimp only [L,Event.code,List.length_cons];rw [value];omega
    have ps:=two_steps m root ext vtx.root_ vtx.rootOut a (L d) M W fit (by omega) (show S≤W by omega)
    have run_:=Suspend.advance one (Suspend.descend ps.1 (original_at v found valid) (Suspend.done ps.2))
    rw [value] at run_
    have base:P≤(v.traffic+1)*P:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
    exact run_.weaken (show J+(S+F+S)≤(v.traffic+1)*P+F by omega) (by omega)
  | packet z=>
    let a:PacketJob:=⟨v.packet z found,v.bs,v.r.node.p,v.packet_width z found,v.port_count z found⟩
    have shape:v.seen=v.packetLookup z found ∧ v.traffic=a.count:=by
      constructor
      · unfold Read.seen;split
        next h=>exact False.elim (Site.noConfusion (h.symm.trans found))
        next z' h=>have same:z'=z:=Site.packet.inj (h.symm.trans found);cases same;rfl
      · unfold Read.traffic;split
        next h=>exact False.elim (Site.noConfusion (h.symm.trans found))
        next z' h=>have same:z'=z:=Site.packet.inj (h.symm.trans found);cases same;rfl
    rw [shape.1] at one where_
    have value:a.job.result=v.display:=v.packet_value z found
    change One m.routine M W J _ (.advance (enter packet a.input)) at one
    change v.q.word.length+a.input.length+a.job.answer.length+a.job.metadata.request.length+v.display.length=d at where_
    have short:a.size≤d:=by dsimp only [PacketJob.size];rw [value];omega
    have pay: H*(a.size+1)^h≤G:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right short 1) _)
    have ended:=packetRun a M W (pay.trans (by omega)) (pay.trans (by omega))
    have act:=Suspend.advance one ended;rw [value] at act
    have p:=Nat.mul_le_mul_left (a.count+1) (show J+G≤P by omega);rw [Nat.mul_add] at p
    have unit:J≤(a.count+1)*J:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
    have local_:=Nat.mul_le_mul_left (a.count+1) pay
    rw [shape.2];exact act.weaken (show J+(a.count+1)*(H*(a.size+1)^h)≤(a.count+1)*P+F by omega) (Nat.zero_le _)

theorem Vertices.uniform {ops:Fin n→Routine} {i root packet ext:Fin n} (vtx:Vertices ops i root packet ext) (m:Table ops):
    ∃A e:ℕ,∀(v:Read) (M W F height:ℕ),let P:=A*(v.r.leaf.source.length+1)^e
    P≤M→P≤W→Entries m.routine ext M W F height v.h→Run m.routine M W ((v.traffic+1)*P+F) (height+1)
      (enter i v.q.word) v.display:=by
  obtain ⟨B,b,work⟩:=vtx.measured m;obtain ⟨C,c,archive⟩:=History.archive_source
  have poly:PolyBound (fun d=>B*(C*(d+1)^c+100*(d+1)^3)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,cost_⟩:=poly;refine ⟨A,e,?_⟩;intro v M W F height;dsimp only;intro frame space_ valid
  let d:=v.r.leaf.source.length;let P:=A*(d+1)^e
  have arch:v.bytes+1≤C*(d+1)^c:=archive v
  have scale:=Bare.scale_cost v.r.leaf
  have ringSize:v.display.length≤100*(d+1)^3:=by
    rw [RingFiles.width];apply Nat.le_trans _ scale
    change v.r.node.ell*PermissionModulusSchedule.degree v.r.node.scale*v.r.node.p≤
      Product.scale v.r.leaf.context_ v.r.node.scale v.r.node.p v.r.node.ell v.r.leaf.N+v.r.leaf.E
    dsimp only [Product.scale];omega
  have fit:B*(v.bytes+v.display.length+1)^b≤P:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _≤C*(d+1)^c+100*(d+1)^3 by omega) b)).trans (cost_ d)
  have run_:=work v M W F height (fit.trans frame) (fit.trans space_) valid
  exact run_.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left _ fit) F) le_rfl

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.Vertices.uniform
