import Paper7.NormalBarrierTracePhysicalOuterStep

/-! The original circuit and field archive determine the entire q² scan.
A two-track ordinary machine returns both the exact cancellation candidate
and the flag for any accepting point. Each occupied tape stays polynomial
in the original archive length at every clock, including between slices. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Q (p:Problem):=2^k p
def last_ (p:Problem):=prefixes (values p) (Q p)
def ballot (p:Problem):Word:=Files.pair [(last_ p).seen] (mask (k p+1) (last_ p).candidate)

theorem degree_file:Prints header (fun p=>tally (k p)):=by
  let c:=fun p:Problem=>ExplicitFile.word p.C;let w:=fun p:Problem=>tally p.w;let m:=fun p:Problem=>RawTape.bits p.m
  exact ((snd_ c (fun p=>Files.pair (w p) (m p))).then_ (snd_ w m)).length_.congr (fun p=>congrArg tally (RawTape.bits_length p.m))
theorem initial_file:Prints header (fun p=>state p 0):=by
  have count_:=Slice.zeros degree_file.successor
  exact (copy header).both ((Slice.zeros degree_file).both ((constant header [false]).both (count_.both (count_.both count_))))
theorem all_slices:TraceClock.Runs header ballot (fun p=>Q p*Q p):=by
  let end_:=fun p=>state p (Q p)
  have saved:Prints end_ (fun p=>stored (k p+1) (last_ p)):=
    (snd_ header (fun p=>Files.pair (mask (k p) (Q p)) (stored (k p+1) (last_ p)))).then_
      (snd_ (fun p=>mask (k p) (Q p)) (fun p=>stored (k p+1) (last_ p)))
  have read_:=read_regs saved
  have post:Prints end_ ballot:=read_.seen.both read_.champ
  have small (p:Problem) (j:ℕ) (_:j≤Q p):(state p j).length≤20*((header p).length+1)^1:=by
    simp only [state,stored,NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_nil,size,pow_one]
    have:=k_room p;omega
  let toJob:=fun z:(Σp,Fin (Q p))=>(⟨z.1,z.2.val,z.2.isLt⟩:Job)
  obtain ⟨D,o,A,e,run_⟩:=step
  have physical:TraceClock.Runs (TraceClock.from_ Q state) (TraceClock.into Q state) (fun x=>Q x.1):=
    ⟨D,o,A,e,fun x=>run_ (toJob x)⟩
  have pos (p:Problem):0<Q p:=by dsimp only [Q];positivity
  exact TraceClock.repeated header ballot Q Q state pos pos 20 1 small initial_file post physical

end Paper7.NormalBarrier.BinaryModulus.Physical.Voting
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.all_slices

