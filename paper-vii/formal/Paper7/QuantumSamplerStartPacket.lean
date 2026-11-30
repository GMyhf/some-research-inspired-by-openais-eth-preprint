import Paper7.QuantumSamplerPhysicalEvents
import Paper7.NativeDfsFileForward

/-! The single unused two-bit tag admits a bare original circuit to the
existing feedback loop. All returning coin files retain their original
format, including both values of the actual coin. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
inductive Envelope where
  | first (z:CircuitInput)
  | later (p:Packet)
def Envelope.a:Envelope→Bool | .first _=>true | .later p=>p.coinBit
def Envelope.b:Envelope→Bool | .first _=>false | .later p=>p.isCoin
def Envelope.rest:Envelope→List Bool | .first z=>z.file | .later p=>p.tail
def Envelope.raw (u:Envelope):=false::u.a::u.b::u.rest
def Envelope.init:Envelope→Bool | .first _=>true | .later _=>false
def Envelope.out:Envelope→List Bool | .first z=>(initFrame z).file | .later p=>p.out
def Envelope.marked (e:Envelope):=e.init::e.raw
theorem mark:Prints Envelope.raw (fun u=>[u.init]):=by
  let bytes:=dropOne (fun _:Envelope=>false) (fun u=>u.a::u.b::u.rest)
  let a:=splitBits Envelope.raw Envelope.a (fun u=>u.b::u.rest) bytes
  let b:=(splitBits Envelope.raw Envelope.b Envelope.rest a.2).1
  let run_:=NativeDfsLeaf.MaskFile.choose b (constant Envelope.raw [false]) a.1
  apply run_.congr
  intro u;cases u with
  | first z=>rfl
  | later p=>cases p <;>rfl
theorem mark_file:Prints Envelope.raw Envelope.marked:=mark.append (copy Envelope.raw)
theorem original_boot:Prints (Envelope.marked∘Envelope.first) (fun z=>(initFrame z).file):=by
  let bare:=CircuitInput.file
  let h:=dropOne (fun _:CircuitInput=>true) (fun z=>false::true::false::bare z)
  let u:=h.then_ (dropOne (fun _=>false) (fun z=>true::false::bare z))
  let v:=u.then_ (dropOne (fun _=>true) (fun z=>false::bare z))
  exact (v.then_ (dropOne (fun _=>false) bare)).then_ boot
def Envelope.runs (D:Decider) (d:Fin D.k) (u:Envelope) (t W:ℕ):Prop:=match u with
  | .first _=>True
  | .later p=>FileCall.Returns D d (Fields.word p.file) (Fields.word p.out) t W

theorem accept_start (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(u:Envelope) (t W:ℕ),
    u.runs D d t W→let P:=C*(u.raw.length+1)^e
    ∃v≤P+t,FileCall.Returns Z o (Fields.word u.raw) (Fields.word u.out) v (P+W):=by
  obtain ⟨L,l,A,a,after_⟩:=Files.forward (dropOne (fun _:Packet=>false) Packet.file) D d
  obtain ⟨R,r,B,b,first_⟩:=original_boot.computes
  let M:=Choice.program L l R r;let m:=Choice.output L l R r
  obtain ⟨Z,o,F,f,tagged⟩:=Files.forward mark_file M m
  have poly_:PolyBound (fun n=>F*(n+1)^f+1+A*(n+2)^a+1+B*(n+2)^b+3*(n+1)+7):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,bill⟩:=poly_
  refine ⟨Z,o,C,e,?_⟩
  intro u t W src
  let n:=u.raw.length;let P:=C*(n+1)^e
  let H:=A*(n+2)^a+1+B*(n+2)^b
  have selected:∃s≤H+t,if Choice.Ports.observed (Fields.word u.marked) then
        FileCall.Returns R r (Fields.word u.marked) (Fields.word u.out) s (H+W)
      else FileCall.Returns L l (Fields.word u.marked) (Fields.word u.out) s (H+W):=by
    rw [show Choice.Ports.observed (Fields.word u.marked)=u.init from Choice.observed_bit ..]
    cases u with
    | first z=>
      obtain ⟨s,hs,real⟩:=first_ z
      change s≤B*(n+2)^b at hs
      exact ⟨s,by dsimp only [H];omega,space_mono real (by change B*(n+2)^b≤H+W;dsimp only [H];omega)⟩
    | later p=>
      obtain ⟨s,hs,real⟩:=after_ p (Fields.word p.out) t W src
      change s≤A*(n+2)^a+1+t at hs
      exact ⟨s,by dsimp only [H];omega,space_mono real (by change max (A*(n+2)^a) W≤H+W;dsimp only [H];omega)⟩
  obtain ⟨s,hs,branch⟩:=selected
  obtain ⟨v,hv,exec⟩:=Choice.selected L l R r _ _ s (H+W) branch
  obtain ⟨j,hj,ret⟩:=tagged u _ v _ exec
  have cap:=bill n;change F*(n+1)^f+1+(A*(n+2)^a)+1+B*(n+2)^b+3*(n+1)+7≤P at cap
  change v≤3*(n+1)+7+s at hv
  change j≤F*(n+1)^f+1+v at hj
  refine ⟨j,by change j≤P+t;dsimp only [H] at hs;omega,space_mono ret ?_⟩
  change max (F*(n+1)^f) (max (3*(n+1)+5) (H+W))≤P+W;dsimp only [H];omega
#print axioms accept_start
end Paper7.QuantumSamplingBranch
end
