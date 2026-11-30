import Paper7.QuantumSamplerDispatchFlags
import Paper7.QuantumPrimeOriginalCall

/-! On the selected fresh-node branch the ordinary transducer preserves
its entire original file over the genuine marginal call. The cheap
branch never invokes that computation. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files QuantumPrimeRoot
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def Node.tagged (z:Node):=true::z.file
def Node.answer (z:Node):=answerFile true z.child.request
def Node.toFrame (z:Node):Frame:=⟨z.i,z.pre,z.short.le⟩
theorem paid (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(z:Node) (t W:ℕ),
      FileCall.Returns D d (Fields.word z.child.request.source) (Fields.word z.answer) t W →
      let P:=C*(z.tagged.length+z.answer.length+1)^e
      ∃u≤P+t,FileCall.Returns Z o (Fields.word z.tagged) (Fields.word (result (decision z.live) z.live)) u (P+W):=by
  let omitFlag:=dropOne (fun _:Node=>true) Node.file
  let src:=fun z:Node=>pair z.answer z.tagged
  let recover:=((copy src).second.then_ omitFlag).both (copy src).first
  exact callback (omitFlag.then_ child_request) (recover.then_ on_reply) D d
theorem cheap_tagged:Computes (fun p:Cheap=>false::p.1.file) (fun p=>p.1.out):=
  (dropOne (fun _:Cheap=>false) (fun p=>p.1.file)).computes.then_ cheap
def Packet.answerLen:Packet→ℕ
  | .fresh_ f=>if short:f.pre.length<f.i.n then (f.node short).answer.length else 0
  | .coin _=>0
def Packet.calls (D:Decider) (d:Fin D.k) (p:Packet) (t W:ℕ):Prop:=
  match p with
  | .fresh_ f=>∀hs:f.pre.length<f.i.n,let z:=f.node hs
      FileCall.Returns D d (Fields.word z.child.request.source) (Fields.word z.answer) t W
  | .coin _=>True
def Packet.scale (p:Packet):=p.file.length+p.answerLen
def Packet.charge (p:Packet) (t:ℕ):=if p.hard then t else 0
theorem picked (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃A a B b:ℕ,∀(p:Packet) (t W:ℕ),p.calls D d t W →
      let n:=p.scale
      let P:=A*(n+2)^a+B*(n+2)^b+3*(n+1)+7
      ∃u≤P+p.charge t,FileCall.Returns Z o (Fields.word (tagFile p)) (Fields.word p.out) u (P+p.charge W):=by
  obtain ⟨L,l,A,a,soft⟩:=cheap_tagged
  obtain ⟨R,r,B,b,hard⟩:=paid D d
  refine ⟨Choice.program L l R r,Choice.output L l R r,A,a,B,b,?_⟩
  intro p t W ok
  let n:=p.scale;let A0:=A*(n+2)^a;let B0:=B*(n+2)^b;let Q:=A0+B0
  have size:p.file.length≤n:=Nat.le_add_right ..
  have selected:∃v≤Q+p.charge t,if Choice.Ports.observed (Fields.word (tagFile p)) then
      FileCall.Returns R r (Fields.word (tagFile p)) (Fields.word p.out) v (Q+p.charge W)
    else FileCall.Returns L l (Fields.word (tagFile p)) (Fields.word p.out) v (Q+p.charge W):=by
    rw [show Choice.Ports.observed (Fields.word (tagFile p))=p.hard from Choice.observed_bit ..]
    by_cases flag:p.hard=true
    · simp only [if_pos flag]
      cases p with
      | coin z=>cases flag
      | fresh_ f=>
        have short:f.pre.length<f.i.n:=by simpa [Packet.hard] using flag
        let z:=f.node short
        obtain ⟨v,fee,h⟩:=hard z t W (ok short)
        have src:tagFile (.fresh_ f)=z.tagged:=by unfold tagFile;rw [flag];rfl
        have out:(Packet.fresh_ f).out=result (decision z.live) z.live:=dif_pos short
        have exp:z.tagged.length+z.answer.length+1=n+2:=by
          change (Packet.fresh_ f).file.length+1+z.answer.length+1=(Packet.fresh_ f).scale+2
          simp only [Packet.scale,Packet.answerLen,dif_pos short,z];omega
        rw [exp] at fee h
        simp only [Packet.charge,if_pos flag]
        refine ⟨v,fee.trans (Nat.add_le_add_right (Nat.le_add_left ..) t),?_⟩
        rw [src,out];exact space_mono h (Nat.add_le_add_right (Nat.le_add_left ..) W)
    · have f:p.hard=false:=by cases h:p.hard <;>simp_all
      simp only [if_neg flag];let p0:Cheap:=⟨p,f⟩
      obtain ⟨v,fee,h⟩:=soft p0
      have len:(false::p.file).length+1≤n+2:=by simp;omega
      have cost:A*((false::p.file).length+1)^a≤Q:=
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_left len a)).trans (Nat.le_add_right ..)
      simp only [Packet.charge,if_neg flag,Nat.add_zero]
      refine ⟨v,fee.trans cost,?_⟩
      rw [tagFile,f];exact space_mono h cost
  obtain ⟨v,fee,h⟩:=selected
  obtain ⟨u,hu,run_⟩:=Choice.selected L l R r _ _ v (Q+p.charge W) h
  have k:(Fields.word (tagFile p)).1≤n+1:=by change p.file.length+1≤n+1;omega
  refine ⟨u,?_,space_mono run_ ?_⟩
  · change u≤A0+B0+3*(n+1)+7+p.charge t;change v≤A0+B0+p.charge t at fee;omega
  · change max (3*(Fields.word (tagFile p)).1+5) (A0+B0+p.charge W)≤A0+B0+3*(n+1)+7+p.charge W;omega
#print axioms picked
end Paper7.QuantumSamplingBranch
end
