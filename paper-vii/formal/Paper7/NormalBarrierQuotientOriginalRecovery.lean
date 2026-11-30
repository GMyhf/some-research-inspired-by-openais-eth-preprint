import Paper7.NormalBarrierQuotientCompletePipeline
import Paper7.NormalBarrierQuotientWinnerOriginal

/-! One fixed ordinary machine starts with the naked original gate
encoding and rank cap. It constructs the field, measures every slice,
recovers the winning spectrum, and returns both the entire ambient
matrix and every quotient truth bit on the very same bounded run. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.OriginalRecovery
open QuadraticVerifier TraceSlices BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting
open SliceScore Gaussian NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def pick (a : Archive) : Case := ⟨a,ChooseSlice.winner a⟩
def chosen (x : Hidden.Job) : Column.Positive := ⟨pick (FromRank.ar x),x.positive.trans_le x.bound⟩
def result_ (x : Hidden.Job) := Recovered.data (chosen x).val

theorem k_le (a : Archive) : degree a≤(ChooseSlice.hdr a).length := by
  change k a.p≤(Files.pair _ (Files.pair _ (RawTape.bits a.p.m))).length
  simp only [NativeDfsLeaf.Product.pair_size,RawTape.bits_length];change a.p.d+1≤_;omega

theorem selected : ScaledRounds.Runs ChooseSlice.hdr (fun a=>Working.compact (pick a))
    (fun a=>(2^degree a)^2) (fun a=>2^degree a) := by
  let b:=fun a : Archive=>mask (degree a) (ChooseSlice.winner a)
  let v:=fun a : Archive=>score a (ChooseSlice.winner a)
  let h:=ChooseSlice.hdr
  let sub:=fun a=>Files.pair (b a) (v a)
  have pair_:=((fst_ h sub).both ((snd_ h sub).then_ (fst_ b v)))
  have extract : Computes ChooseSlice.result_ (fun a=>Working.compact (pick a)) :=
    pair_.computes.source_congr (fun a=>(ChooseSlice.outputs a).symm)
  have raw : ScaledRounds.Runs ChooseSlice.hdr ChooseSlice.result_ (fun a=>(2^degree a)^2) (fun a=>2^degree a) := by
    simpa only [sq,ChooseSlice.Q_] using ChooseSlice.work
  apply ScaledRounds.after_poly raw extract (fun _=>by positivity) (fun _=>Nat.two_pow_pos _) 12 1
  intro a;have size:=score_size a (ChooseSlice.winner a);have dk:=k_le a
  rw [ChooseSlice.outputs];simp only [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size,pow_one];omega

theorem named : ScaledRounds.Runs FromRank.source_ (fun x=>QuotientFile.encode (result_ x))
    (fun x=>(2^Hidden.K x)^2) (fun x=>2^Hidden.K x) := by
  apply FromRank.with_archive
  let hdr:=fun x=>ChooseSlice.hdr (FromRank.ar x)
  let short:=fun x=>Working.compact (pick (FromRank.ar x))
  let time:=fun x : Hidden.Job=>(2^Hidden.K x)^2
  let lim:=fun x : Hidden.Job=>2^Hidden.K x
  have pos (x : Hidden.Job) : 0<time x := by dsimp [time];positivity
  have first : ScaledRounds.Runs hdr short time lim := by
    obtain ⟨D,o,A,e,go⟩:=selected;refine ⟨D,o,A,e,?_⟩;intro x
    simpa only [hdr,short,time,lim,FromRank.degree_eq] using go (FromRank.ar x)
  have last_ : ScaledRounds.Runs short (fun x=>QuotientFile.encode (result_ x)) time lim := by
    obtain ⟨D,o,A,e,go⟩:=Complete.from_compact;refine ⟨D,o,A,e,?_⟩;intro x
    simpa only [Complete.selected,Complete.data_,Complete.q_,Gaussian.q,Gaussian.k_,chosen,pick,time,lim,
      result_,short,FromRank.degree_eq,sq] using go (chosen x)
  apply ScaledRounds.compose first last_ pos (fun _=>le_rfl) (fun _=>le_rfl) (fun _=>le_rfl) (fun _=>le_rfl) 5 1
  intro x;have dk:=k_le (FromRank.ar x)
  change (Files.pair (ChooseSlice.hdr (FromRank.ar x)) (mask (degree (FromRank.ar x)) _)).length≤5*((ChooseSlice.hdr (FromRank.ar x)).length+1)^1
  rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size,pow_one];omega

theorem correct (x : Hidden.Job) (cap : dimension (Hidden.predicate x)≤x.r) :
    (result_ x).rank=dimension (Hidden.predicate x) ∧ Function.Surjective (outputMap (result_ x)) ∧
    (∀ v,outputBit (result_ x) v=Hidden.predicate x v) ∧
    ∀ e (L : X x.w→ₗ[F]X e) (g : X e→Bool),Hidden.predicate x=g ∘ L → (result_ x).rank≤e :=
  Recovered.exact (chosen x).val (FromRank.full x cap)

theorem original : ∃M : Decider,∃o : Fin M.k,∃A e : ℕ,∀x : Hidden.Job,
    let P:=A*(x.w+(Code.write x.C).length+1)^e
    ∃ t≤4^x.r*P,FileCall.Returns M o (Fields.word (FromRank.bare x)) (Fields.word (QuotientFile.encode (result_ x))) t (2^x.r*P) ∧
      (dimension (Hidden.predicate x)≤x.r →
       (result_ x).rank=dimension (Hidden.predicate x) ∧ Function.Surjective (outputMap (result_ x)) ∧
       (∀v,outputBit (result_ x) v=Hidden.predicate x v) ∧
       ∀ e (L : X x.w→ₗ[F]X e) (g : X e→Bool),Hidden.predicate x=g ∘ L → (result_ x).rank≤e) := by
  obtain ⟨M,o,A,e,run_⟩:=FromRank.naked named
  exact ⟨M,o,A,e,fun x=>by obtain ⟨t,ct,done_⟩:=run_ x;exact ⟨t,ct,done_,correct x⟩⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.OriginalRecovery
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.OriginalRecovery.original

