import Paper7.NormalBarrierSparseWalshCITapePhysicalContraction
import Paper7.NormalBarrierSparseWalshCITapeInitializeRounds
import Paper7.NormalBarrierSparseWalshCITapeVolumeLoop

/-! One fixed reconstruction machine iterates from the real measured
bank and empty model, requests its own final stop, and returns the
certified terminal bank/model packet on the same ordinary tape. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds
open QuadraticVerifier QuotientRecovery TapeSeed MomentRows SparseRounds ModelProjection
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def Problem.source (a:Problem):=a.p.source
def Problem.vol (a:Problem) (t:ℕ):=2^(a.p.B t)
def model (a:Problem) (t:ℕ) (tp:0<t) (j:ℕ):Model:=(iter a t tp j).model a.positive
def state (a:Problem) (t:ℕ) (tp:0<t) (j:ℕ):=CountPrefix.frame (rounds a.p-j) ((model a t tp j).input t)
structure Tick where
  a:Problem
  i:Fin (rounds a.p)
def Tick.source (r:Tick):=r.a.source
def Tick.old (t:ℕ) (tp:0<t) (r:Tick):=model r.a t tp r.i.val
def Tick.next (t:ℕ) (tp:0<t) (r:Tick):=model r.a t tp (r.i.val+1)
def Tick.left (r:Tick):=rounds r.a.p-(r.i.val+1)
theorem body_step (t:ℕ) (tp:0<t):LinearPipeline.Stage Tick.source (fun r=>(r.old t tp).input t) (fun r=>(r.next t tp).input t) := by
  let base:=fun r:Tick=>(r.old t tp).state t
  let out:=fun r:Tick=>(r.next t tp).state t
  obtain ⟨at_,bt⟩:=ResidualRows.short_ t tp
  let bank:=fun r:Tick=>(base r).bankRows;let fresh:=fun r:Tick=>(out r).modelRows
  have smallA:MarkedRows.compact Tick.source bank:=LinearPipeline.compactIndex at_ base
  have smallB:MarkedRows.compact Tick.source fresh:=LinearPipeline.compactIndex bt out
  have raw:=MarkedRows.half (@ResidualRows.State.source t) (@ResidualRows.State.bankRows t) (@ResidualRows.State.modelRows t) at_ bt false
  have copy_:LinearPipeline.Stage Tick.source (fun r=>(r.old t tp).input t) (fun r=>Scratch.Map.records (bank r)):=
    LinearPipeline.specialize raw base (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
  have update:LinearPipeline.Stage Tick.source (fun r=>(r.old t tp).input t) (fun r=>Scratch.Map.records (fresh r)):=
    LinearPipeline.specialize (TrimRows.stepRun t tp) (Tick.old t tp) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
  exact MarkedRows.store copy_ update smallA smallB
theorem current (r:Tick) (t:ℕ) (tp:0<t):CountPrefix.frame (r.left+1) ((r.old t tp).input t)=state r.a t tp r.i.val:=by
  apply congrArg (fun n=>CountPrefix.frame n ((r.old t tp).input t))
  have h:=r.i.isLt;dsimp only [Tick.left];omega
theorem next (r:Tick) (t:ℕ) (tp:0<t):decide (r.left=0)::CountPrefix.frame r.left ((r.next t tp).input t)=
    decide (r.i.val+1=rounds r.a.p)::state r.a t tp (r.i.val+1):=by
  apply congrArg (fun b=>b::state r.a t tp (r.i.val+1))
  apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];have h:=r.i.isLt;dsimp only [Tick.left];omega
theorem tick (t:ℕ) (tp:0<t):LinearPipeline.Stage Tick.source (fun r=>false::state r.a t tp r.i.val)
    (fun r=>decide (r.i.val+1=rounds r.a.p)::state r.a t tp (r.i.val+1)) :=
  LinearPipeline.specialize (CountPrefix.controlled Tick.left (body_step t tp)) id (fun _=>rfl)
    (fun r=>congrArg (List.cons false) (current r t tp)) (fun r=>next r t tp)
theorem state_size (t:ℕ) (tp:0<t):∃A e:ℕ,∀a:Problem,∀j≤rounds a.p,(state a t tp j).length≤a.vol t*(A*(a.source.length+1)^e) := by
  obtain ⟨G,g,n⟩:=LinearPipeline.shortNat (RoundStart.count_ (p:=Problem.p) (Files.copy Problem.source).computes)
  obtain ⟨S,s,v⟩:=RoundVolume.original t tp
  have poly:PolyBound (fun h=>G*(h+1)^g+1+S*(h+1)^s):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,?_⟩;intro a j _
  have nc:rounds a.p≤G*(a.source.length+1)^g:=n a
  have sc:((model a t tp j).input t).length≤a.vol t*(S*(a.source.length+1)^s):=v (model a t tp j)
  have extra:G*(a.source.length+1)^g+1≤a.vol t*(G*(a.source.length+1)^g+1):=Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  apply le_trans _ (Nat.mul_le_mul_left (a.vol t) (pay a.source.length))
  rw [Nat.mul_add (a.vol t) _ (S*_)];simp only [state,CountPrefix.frame,List.length_append,tally,List.length_replicate,List.length_cons];omega
theorem iterated (t:ℕ) (tp:0<t):LinearPipeline.Across Problem.source (fun a=>state a t tp 0) (fun a=>state a t tp (rounds a.p)) (fun a=>a.vol t) := by
  have count:=LinearPipeline.shortNat (RoundStart.count_ (p:=Problem.p) (Files.copy Problem.source).computes)
  apply LinearPipeline.repeated Problem.source (fun a=>a.vol t) (fun a=>rounds a.p) (fun a j=>state a t tp j)
    (fun _=>Nat.two_pow_pos _) (fun _=>Nat.succ_pos _) count (state_size t tp)
  obtain ⟨D,o,A,e,run⟩:=tick t tp
  exact ⟨D,o,A,e,fun a j h=>run ⟨a,⟨j,h⟩⟩⟩
theorem init (a:Problem) (t:ℕ) (tp:0<t):CountPrefix.frame (RoundStart.count a.p) (RoundStart.empty a.p t)=state a t tp 0:=rfl
theorem start (t:ℕ) (tp:0<t):LinearPipeline.Fast Problem.source (fun a=>state a t tp 0) (fun a=>a.vol t) := by
  obtain ⟨D,o,A,e,h⟩:=RoundStart.original t tp;refine ⟨D,o,A,e,?_⟩;intro a
  obtain ⟨u,cu,done_⟩:=h a.p;exact ⟨u,cu,done_⟩
theorem endpoint (t:ℕ) (tp:0<t):LinearPipeline.Fast Problem.source (fun a=>(model a t tp (rounds a.p)).input t) (fun a=>a.vol t) := by
  have all_:=LinearPipeline.followed (fun _=>Nat.two_pow_pos _) (start t tp) (iterated t tp)
  have dropped:=CountPrefix.body Problem.source (fun a=>(model a t tp (rounds a.p)).input t) (fun a=>rounds a.p-rounds a.p)
  exact LinearPipeline.compose (fun _=>Nat.two_pow_pos _) all_ dropped
end Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds
#print axioms Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds.body_step
#print axioms Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds.endpoint
