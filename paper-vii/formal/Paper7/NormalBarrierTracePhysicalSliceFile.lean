import Paper7.NormalBarrierTracePhysicalSlice
import Paper7.NormalBarrierTracePhysicalClock

/-! A complete trace slice from the bare circuit, modulus and B. Only
the k-bit counter visits the q field elements. The exact answer uses
k+1 occupied cells, including the count q when every point accepts. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Slice
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def value (p:Context):=count p (2^width p)
def answer (p:Context):Word:=mask (width p+1) (value p)

theorem dimensions:Prints tag_ (fun p=>tally (width p)):=by
  let g:=fun p:Context=>ExplicitFile.word p.C;let W:=fun p:Context=>tally p.w
  let M:=fun p:Context=>RawTape.bits p.m;let B:=fun p:Context=>RawTape.bits p.b
  let r:=fun p:Context=>Files.pair (M p) (B p)
  exact (((snd_ g (fun p=>Files.pair (W p) (r p))).then_ (snd_ W r)).then_
    (fst_ M B)).length_.congr (fun p=>congrArg tally (RawTape.bits_length p.m))
theorem zeros {α:Type} {src:α→Word} {n:α→ℕ} (size_:Prints src (fun x=>tally (n x))):
    Prints src (fun x=>mask (n x) 0):=by
  apply (size_.then_ (substitute _ (fun _=>[false]))).congr;intro x
  rw [←List.map_eq_flatMap,List.map_const',mask,NativeBinary.low_zero];simp only [tally,List.length_replicate]
theorem initial_file:Prints tag_ (fun p=>state p 0):=(copy tag_).both ((zeros dimensions).both (zeros dimensions.successor))
theorem degree_le (p:Context):width p≤(tag_ p).length:=by
  simp only [tag_,NativeDfsLeaf.Product.pair_size,RawTape.bits_length,width];omega
theorem file:TraceClock.Runs tag_ answer (fun p=>2^width p):=by
  let n:=fun p:Context=>2^width p
  let pos (p:Context):0<n p:=by dsimp only [n];positivity
  have room (p:Context) (j:ℕ) (_:j≤n p):(state p j).length≤8*((tag_ p).length+1)^1:=by
    simp only [state,NativeDfsLeaf.Product.pair_size,size,pow_one];have:=degree_le p;omega
  have final_:Prints (fun p=>state p (n p)) answer:=
    (snd_ tag_ (fun p=>Files.pair (mask (width p) (n p)) (answer p))).then_
      (snd_ (fun p=>mask (width p) (n p)) answer)
  let job:=fun v:(Σp,Fin (n p))=>(⟨v.1,v.2.val,v.2.isLt⟩:Job)
  have kernel:TraceClock.Runs (TraceClock.from_ n state) (TraceClock.into n state) (fun _=>1):=
    TraceClock.ordinary (one_step.reindex job)
  obtain ⟨D,o,A,e,run_⟩:=TraceClock.repeated tag_ answer n (fun _=>1) state pos (fun _=>(by decide:0<(1:ℕ)))
    8 1 room initial_file final_ kernel
  refine ⟨D,o,A,e,?_⟩;intro p;simpa only [Nat.mul_one] using run_ p
end Paper7.NormalBarrier.BinaryModulus.Physical.Slice
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Slice.file

