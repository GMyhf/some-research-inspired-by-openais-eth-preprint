import Paper7.NormalBarrierSparseWalshCITapeMomentEmit

/-! From the physically emitted coordinate records, produce every
scaled signed update and group all of them by their actual seed,
mask and compressed address in one ordinary execution. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers TapeSeed RawJobs

def bound (p:Origin) (t:ℕ):=2*p.source.length+5*p.B t+2*(seeds p t*masks p)+8
theorem compact (p:Origin) (t:ℕ) (r:Raw t) (h:r∈jobs p t):(Raw.file r).length≤bound p t := by
  obtain ⟨same,room⟩:=members p t r h
  simp only [Raw.file,FieldScan.size,encode_length,same,bound,seeds,masks];omega

def unsorted (p:Origin) (t:ℕ):=SignedGroup.source (W p t) (keyWidth p t) (all_ p t)
def merged (p:Origin) (t:ℕ):=SignedGroup.result (W p t) (keyWidth p t) (all_ p t)

theorem sent (t:ℕ) (tp:0<t):
    LinearPipeline.Stage Origin.source (fun p=>p.labeled t) (fun p=>unsorted p t) := by
  obtain ⟨head_,e⟩:=short t tp
  obtain ⟨D,o,A,a,emit⟩:=MapRows.physical (program t) head_ e
  let src:=Origin.source
  have own:Computes src (Origin.source∘id):=(copy src).computes
  obtain ⟨b,q,mask,_,_⟩:=dims t tp own
  have n:=ShortFiles.length_ (copy src).computes
  have small:N src (fun p=>bound p t):=plus (plus (plus (mul (const src 2) n) (mul (const src 5) b))
    (mul (const src 2) (mul q mask))) (const src 8)
  obtain ⟨J,j,width⟩:=LinearPipeline.shortNat small
  have poly:PolyBound (fun n=>A*(J*(n+1)^j+1)^a):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨D,o,K,k,?_⟩;intro p
  obtain ⟨u,cu,run⟩:=emit (bound p t) (jobs p t) (compact p t)
  have input:MapRows.file (program t) (jobs p t)=p.labeled t:=job_source p t
  rw [input,file] at run;rw [input] at cu
  have cost:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ (width p)) a)
  exact ⟨u,cu.trans (Nat.mul_le_mul_left _ (cost.trans (rate (p.source.length)))),run⟩

theorem sorted (t:ℕ) (tp:0<t):LinearPipeline.Stage Origin.source (fun p=>unsorted p t) (fun p=>merged p t) := by
  obtain ⟨D,o,A,a,work⟩:=SignedGroup.buckets
  have own:Computes Origin.source (Origin.source∘id):=(copy Origin.source).computes
  obtain ⟨_,_,_,w,k⟩:=dims t tp own
  obtain ⟨G,g,small⟩:=LinearPipeline.shortNat (plus k w)
  have poly:PolyBound (fun n=>A*(G*(n+1)^g+1)^a):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,rate⟩:=poly
  refine ⟨D,o,C,c,?_⟩;intro p
  have width:∀r∈all_ p t,r.1.length=keyWidth p t:=by
    intro a h;obtain ⟨r,mem,where_⟩:=List.mem_flatMap.mp h;rw [←(members p t r mem).1];exact term_width r a where_
  obtain ⟨u,cu,run⟩:=work (W p t) (keyWidth p t) (all_ p t) width
  have qty:(all_ p t).length≤(unsorted p t).length:=by
    simpa only [List.length_map] using TapeFold.count TapeSort.setup (keyWidth p t) ((all_ p t).map (SignedGroup.ticket (W p t)))
  have dim:keyWidth p t+W p t≤G*(p.source.length+1)^g:=small p
  have cost: A*(keyWidth p t+W p t+1)^a≤C*(p.source.length+1)^c:=
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ dim) a)).trans (rate p.source.length)
  exact ⟨u,cu.trans (Nat.mul_le_mul (Nat.succ_le_succ qty) cost),run⟩

theorem merged_source (t:ℕ) (tp:0<t):
    LinearPipeline.Fast Origin.source (fun p=>merged p t) (fun p=>2^(p.B t)):=
  LinearPipeline.compose (fun _=>Nat.two_pow_pos _) (LinearPipeline.compose (fun _=>Nat.two_pow_pos _) (labeled_source t tp) (sent t tp)) (sorted t tp)

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.merged_source

