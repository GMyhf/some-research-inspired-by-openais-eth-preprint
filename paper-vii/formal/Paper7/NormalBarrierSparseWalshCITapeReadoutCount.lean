import Paper7.NormalBarrierSparseWalshCITapeOutputStreams

/-! Count extraction includes the all-rejecting circuit and a missing
stored zero address. The fallback sign-and-magnitude zero has the
original circuit width, obtained from its own immutable bank. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ReadoutCount
open QuadraticVerifier QuotientRecovery TapeSeed MomentRows SparseRounds PhysicalRounds RecoveredPairs OutputDigits OutputStreams
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

def header (t:ℕ):MapRows.Spec (MomentRows.Input t):=⟨RoundStart.file,fun r=>r.p.source,fun _=>[]⟩
theorem frozen (p:Origin) (t:ℕ):MapRows.result (header t) (RoundStart.jobs p t)=p.source := by
  have pos:MomentRows.order p t≠[]:=VectorRows.nonempty (VectorRows.observed p t)
  unfold MapRows.result RoundStart.jobs
  cases eq_:MomentRows.order p t with
  | nil=>exact (pos eq_).elim
  | cons a xs=>simp [header]
theorem root (t:ℕ) (tp:0<t):LinearPipeline.Stage Problem.source (fun a=>MomentRows.bank a.p t) Problem.source := by
  have collect:=MarkedRows.mapped Origin.source (header t) (fun p=>RoundStart.jobs p t)
    (RoundStart.src t) (constant _ []).computes (RoundStart.small t tp)
  exact LinearPipeline.specialize collect Problem.p (fun _=>rfl) (fun a=>RoundStart.input a.p t) (fun a=>frozen a.p t)
theorem compactStage {I:Type} {s x y:I→Word} (actual:Computes x y)
    (short:∃G g:ℕ,∀i,(x i).length≤G*((s i).length+1)^g):LinearPipeline.Stage s x y := by
  obtain ⟨G,g,fit⟩:=short;obtain ⟨D,o,A,e,run⟩:=actual
  have poly:PolyBound (fun n=>A*(G*(n+1)^g+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,fee⟩:=poly;refine ⟨D,o,K,k,?_⟩;intro i;obtain ⟨u,cu,done_⟩:=run i
  have cap:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ (fit i)) e)
  exact ⟨u,(cu.trans (cap.trans (fee (s i).length))).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),TapeSort.clock done_⟩
def direct (a:Problem):=signed a.p.n (TraceSlices.accepted a.p.c.eval:ℤ)
def input (a:Problem) (t:ℕ) (tp:0<t):=Files.pair a.source (opt a t tp)
theorem size (a:Problem) (t:ℕ) (tp:0<t):(opt a t tp).length≤a.p.n+2:=by
  unfold opt;split
  · rw [signed_length]
  · exact Nat.zero_le _
theorem short (t:ℕ) (tp:0<t):∃G g:ℕ,∀a:Problem,(input a t tp).length≤G*(a.source.length+1)^g:=by
  have wn:N Problem.source (fun a=>a.p.n):=TapeSeed.width_.reindex Problem.p
  obtain ⟨P,e,b⟩:=LinearPipeline.shortNat wn
  have poly:PolyBound (fun n=>2*n+P*(n+1)^e+3):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨G,g,rate⟩:=poly;refine ⟨G,g,?_⟩;intro a;apply le_trans _ (rate a.source.length)
  rw [input,NativeDfsLeaf.Product.pair_size];change 2*a.source.length+(opt a t tp).length+1≤2*a.source.length+P*(a.source.length+1)^e+3
  have lim:=size a t tp;have width_:=b a;omega
theorem solve (t:ℕ) (tp:0<t):Computes (fun a=>input a t tp) direct := by
  let s:=fun a=>input a t tp
  have step:Computes s s:=(Files.copy s).computes
  have held:Computes s (Origin.source∘Problem.p):=step.first
  have raw:Computes s (fun a=>opt a t tp):=step.second
  have width:=held.then_ (TapeSeed.width_.reindex Problem.p)
  have zero_:Computes s (fun a=>signed a.p.n 0):=signedCode width (Taylor.zero_ s _ (plus width (const s 2))) (fun _=>by rw [abs_zero];positivity)
  apply (Loops.choose (ShortFiles.empty_ raw) zero_ raw).congr;intro a
  by_cases yes:(0:X a.p.v)∈keys a t tp
  · have v:opt a t tp=direct a:=by unfold opt;rw [if_pos yes,RecoveredPairs.zero];rfl
    rw [v];rfl
  · have none:opt a t tp=[]:=by unfold opt;rw [if_neg yes]
    have h:target a.p.c 0=0:=by by_contra nz;exact yes (relevant a t tp 0 nz)
    have z:(TraceSlices.accepted a.p.c.eval:ℤ)=0:=by rw [←RecoveredPairs.zero,coeff,h,Int.zero_ediv]
    rw [none];change signed a.p.n 0=signed a.p.n (TraceSlices.accepted a.p.c.eval:ℤ);rw [z]
theorem count (t:ℕ) (tp:0<t):LinearPipeline.Stage Problem.source (fun a=>measured a t tp) direct := by
  let head:=LinearPipeline.trans (originalOnly t tp) (root t tp)
  let tail:=LinearPipeline.trans (modelOnly t tp) (optional t tp)
  exact LinearPipeline.trans (LinearPipeline.both head tail) (compactStage (solve t tp) (short t tp))
theorem machine (t:ℕ) (tp:0<t):LinearPipeline.Fast Problem.source (fun a=>Files.pair (direct a) (spectrum a t tp)) (fun a=>a.vol t):=
  LinearPipeline.compose (fun _=>Nat.two_pow_pos _) (PhysicalRounds.endpoint t tp)
    (LinearPipeline.both (count t tp) (LinearPipeline.trans (modelOnly t tp) (OutputStreams.list t tp)))
end Paper7.NormalBarrier.SparseWalshCI.ReadoutCount
#print axioms Paper7.NormalBarrier.SparseWalshCI.ReadoutCount.machine
