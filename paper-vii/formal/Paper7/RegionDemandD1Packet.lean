import Paper7.RegionDemandD2Incidence
import Paper7.NativeDfsVertexExecution
/-! The created-vertex branch uses only its archived birth data and the
requested port word. Its count multiplies the clock, with polynomial
workspace even for exponentially many packet terms. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsLeaf NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

structure PacketJob where
  birth:Birth
  bits:Word
  width:ℕ
  fits:birth.z.w≤width
  ordered:bits.length=birth.ports.length

def PacketJob.job (p:PacketJob):CreatedEntry:=p.birth.meta p.bits p.width p.fits
def PacketJob.input (p:PacketJob):Word:=p.job.metadata.file true
def PacketJob.count (p:PacketJob):ℕ:=(p.birth.create p.bits).count
def PacketJob.size (p:PacketJob):ℕ:=p.input.length+p.job.metadata.request.length+p.job.answer.length+p.job.result.length

structure PacketRoutine where
  routine:Routine
  A:ℕ
  e:ℕ
  run_:∀p:PacketJob,let P:=A*(p.size+1)^e
    ∃t≤(p.count+1)*P,routine.takes (false::p.input) (.complete p.job.result:Event).code t P

theorem sealed:Nonempty PacketRoutine:=by
  obtain ⟨S,o,B,b,born⟩:=Birth.ordinary
  obtain ⟨Q,q,A,a,convert⟩:=LocalCall.created S o
  let src:=fun p:PacketJob=>false::p.input
  have before:Prints src PacketJob.input:=dropOne (fun _:PacketJob=>false) PacketJob.input
  have final:Prints (fun p:PacketJob=>pair p.job.result (src p)) (fun p=>(Event.complete p.job.result).code):=
    (fst_ (fun p:PacketJob=>p.job.result) src).tag true
  obtain ⟨Z,z,H,h,finish⟩:=callback before final Q q
  have poly:PolyBound (fun n=>B*(n+1)^b+A*(n+1)^a+H*(n+2)^h):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,paid⟩:=poly;refine ⟨⟨⟨Z,z⟩,C,c,?_⟩⟩;intro p
  let n:=p.size;let P:=C*(n+1)^c;let U:=B*(p.job.metadata.request.length+1)^b
  let F:=A*(p.input.length+p.job.answer.length+1)^a
  let G:=H*((src p).length+p.job.result.length+1)^h
  obtain ⟨u,hu,root⟩:=born p.birth p.bits p.width p.fits p.ordered
  obtain ⟨v,hv,word⟩:=convert p.job u U root
  obtain ⟨t,ht,exec⟩:=finish p v (F+U) word
  have f1:U≤B*(n+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [n,PacketJob.size];omega) b)
  have f2:F≤A*(n+1)^a:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [n,PacketJob.size];omega) a)
  have f3:G≤H*(n+2)^h:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [src,n,PacketJob.size];rw [List.length_cons];omega) h)
  have fee:B*(n+1)^b+A*(n+1)^a+H*(n+2)^h≤P:=paid n
  have max_:G+F+U≤P:=by omega
  have large:G+F≤(p.count+1)*(G+F):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have bound:=Nat.mul_le_mul_left (p.count+1) max_;rw [Nat.mul_add] at bound
  change u≤(p.count+1)*U at hu;change v≤F+u at hv;change t≤G+v at ht
  exact ⟨t,show t≤(p.count+1)*P by omega,space_mono exec (show G+(F+U)≤P by omega)⟩

theorem PacketRoutine.paid {ops:Fin n→Routine} (m:Table ops) (i:Fin n) (s:PacketRoutine)
    (sel:ops i=s.routine):∃A e:ℕ,∀(j:PacketJob) (M W:ℕ),let P:=A*(j.size+1)^e
    P≤M→P≤W→Suspend.Run m.routine M W ((j.count+1)*P) 0 (enter i j.input) j.job.result:=by
  have poly:PolyBound (fun x=>i.val+x+3+1+m.A*(i.val+x+3)^m.e+s.A*(x+1)^s.e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=poly;refine ⟨A,e,?_⟩;intro j M W;dsimp only;intro frame space_
  let N:=j.size;let x:=enter i j.input;let G:=m.A*(x.length+1)^m.e;let H:=s.A*(N+1)^s.e;let P:=A*(N+1)^e
  obtain ⟨u,hu,act⟩:=s.run_ j
  have base:(ops i).takes (false::j.input) (Event.complete j.job.result).code u H:=sel ▸ act
  obtain ⟨v,hv,ret⟩:=entering m i j.input _ u H base
  have input:x.length+1≤ i.val+N+3:=by
    simp only [x,enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];dsimp only [N,PacketJob.size];omega
  have out:(Event.complete j.job.result).code.length≤N+1:=by dsimp only [N,PacketJob.size,Event.code,List.length_cons];omega
  have dispatch:G≤m.A*(i.val+N+3)^m.e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left input _)
  have bill:i.val+N+3+1+m.A*(i.val+N+3)^m.e+H≤P:=fee N
  have raw:P≤M:=frame;have work:P≤W:=space_
  have overhead:1+G≤(j.count+1)*(1+G):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have more:=Nat.mul_le_mul_left (j.count+1) (show 1+G+H≤P by omega);rw [Nat.mul_add] at more
  change u≤(j.count+1)*H at hu;change v≤G+u at hv
  have actual:=space_mono ret (show G+H≤W by omega)
  have run_:=Suspend.One.of_return (show x.length≤M by omega) (show (Event.complete j.job.result).code.length≤M by omega) actual
  exact Suspend.done (run_.weaken (show 1+v≤(j.count+1)*P by omega))

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.sealed
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.PacketRoutine.paid
