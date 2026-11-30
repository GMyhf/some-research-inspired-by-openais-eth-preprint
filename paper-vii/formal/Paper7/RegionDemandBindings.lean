import Paper7.RegionDemandStackDialogue
import Paper7.NativeDfsFilePartition
/-! A second, explicitly marked return address permits an outer regional
D2 continuation to receive a completed ground word. Ordinary successor
returns continue through the original ground dispatcher's own saved word. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Suspend
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def bound (ctx answer:Word):Word:=StackFile.resume (true::ctx) answer

structure Packet where
  returning:Bool
  region:Bool
  content:Word
  reply:Word

def Packet.payload (p:Packet):Word:=if p.returning then pair (p.region::p.content) p.reply else p.content
def Packet.file (p:Packet):Word:=p.returning::p.payload
def Packet.useBack (p:Packet):Bool:=p.returning && p.region
def Packet.tagged (p:Packet):Word:=p.useBack::p.file

theorem labelled:Prints Packet.file Packet.tagged:=by
  have bit:=NativeDfsLeaf.MaskFile.takeBit Packet.returning Packet.payload
  let ordinary:=fun p:Packet=>{p with returning:=false}
  let back:=fun p:Packet=>{p with returning:=true}
  apply partition Packet.file Packet.tagged Packet.returning bit ordinary back
  · exact (copy (Packet.file∘ordinary)).tag false
  · have raw:Prints (Packet.file∘back) (fun p:Packet=>pair (p.region::p.content) p.reply):=
      dropOne (fun _:Packet=>true) _
    have mark:=raw.first.then_ (NativeDfsLeaf.MaskFile.takeBit Packet.region Packet.content)
    exact mark.append (copy (Packet.file∘back))
  · intro p;rcases p with ⟨r,b,ctx,ans⟩;cases r
    · exact Or.inl ⟨⟨false,b,ctx,ans⟩,rfl,rfl⟩
    · exact Or.inr ⟨⟨true,b,ctx,ans⟩,rfl,rfl⟩

theorem select_ (original back:Routine):∃R:Routine,∃A e:ℕ,∀(p:Packet) (y:Word) (t W:ℕ),
    (if p.useBack then back else original).takes p.file y t W→let P:=A*(p.file.length+1)^e
    ∃u≤P+t,R.takes p.file y u (P+W):=by
  obtain ⟨Q,B,b,route⟩:=Routines.marked original back
  obtain ⟨Z,z,H,h,before⟩:=forward labelled Q.device Q.out
  have poly:PolyBound (fun n=>B*(n+1)^b+H*(n+1)^h+1):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨⟨Z,z⟩,A,e,?_⟩
  intro p y t W act
  obtain ⟨v,hv,selected⟩:=route p.useBack p.file y t W act
  obtain ⟨u,hu,go⟩:=before p (Fields.word y) v _ selected
  have room:=pay p.file.length;dsimp only at room
  change v≤B*(p.file.length+1)^b+t at hv
  change u≤H*(p.file.length+1)^h+1+v at hu
  exact ⟨u,by omega,space_mono go (by omega)⟩

theorem extended (D:Decider) (d:Fin D.k) (enter back:Routine):
    ∃dr:Driver D d enter,∀(ctx answer:Word) (ev:Event) (t W:ℕ),back.takes (bound ctx answer) ev.code t W→
    let P:=dr.A*((bound ctx answer).length+1)^dr.e
    ∃u≤P+t,dr.device.takes (bound ctx answer) ev.code u (P+W):=by
  obtain ⟨base⟩:=exists_driver D d enter
  obtain ⟨R,B,b,select⟩:=select_ base.device back
  have poly:PolyBound (fun n=>base.A*(n+1)^base.e+B*(n+3)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  have lift (p:Packet) (n t W:ℕ) (y:Word) (normal:p.useBack=false) (size:p.file.length≤n+2)
      (work:∃u≤base.A*(n+1)^base.e+t,base.device.takes p.file y u (base.A*(n+1)^base.e+W)):
      ∃v≤A*(n+1)^e+t,R.takes p.file y v (A*(n+1)^e+W):=by
    obtain ⟨u,hu,ret⟩:=work
    have ok:(if p.useBack then back else base.device).takes p.file y u (base.A*(n+1)^base.e+W):=by rw [normal];exact ret
    obtain ⟨v,hv,run_⟩:=select p y u _ ok
    have small:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show p.file.length+1≤n+3 by omega) b)
    have fee:=pay n;dsimp only at fee
    change v≤B*(p.file.length+1)^b+u at hv
    exact ⟨v,by omega,space_mono run_ (by omega)⟩
  let newDriver:Driver D d enter:=by
    refine ⟨R,A,e,?_,?_,?_⟩
    · intro q ev t W go
      let p:Packet:=⟨false,false,false::q,[]⟩
      exact lift p q.length t W ev.code rfl le_rfl (base.enter_ q ev t W go)
    · intro m t W run_
      let p:Packet:=⟨false,false,true::source m,[]⟩
      have size:p.file.length≤(source m).length+m.op.wire.length+2:=by change (source m).length+2≤_;omega
      exact lift p ((source m).length+m.op.wire.length) t W (event m).code rfl size (base.ground_ m t W run_)
    · intro r
      let p:Packet:=⟨true,false,pair r.origin r.ctx,r.answer⟩
      have cap:p.file.length≤r.body.length+2:=by change r.body.length+1≤_;omega
      have ready:=lift p r.body.length 0 0 r.event.code rfl cap (by simpa only [Nat.add_zero] using base.resume_ r)
      simpa only [Nat.add_zero] using ready
  /- The projected constants and machine are fixed by the preceding construction. -/
  refine ⟨newDriver,?_⟩
  intro ctx answer ev t W act
  let p:Packet:=⟨true,true,ctx,answer⟩
  obtain ⟨u,hu,run_⟩:=select p ev.code t W act
  have cap:=pay p.file.length;dsimp only at cap
  have le_:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show p.file.length+1≤p.file.length+3 by omega) b)
  change u≤B*(p.file.length+1)^b+t at hu
  exact ⟨u,show u≤A*(p.file.length+1)^e+t by omega,space_mono run_ (show B*(p.file.length+1)^b+W≤A*(p.file.length+1)^e+W by omega)⟩

end Paper7.RegionHierarchy.Deployment.Demand.Suspend
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Suspend.extended
