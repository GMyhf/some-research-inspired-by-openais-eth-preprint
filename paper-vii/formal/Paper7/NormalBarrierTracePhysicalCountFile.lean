import Paper7.NormalBarrierTracePhysicalPromises
/-! A complete initialized-field call on its original circuit: extract the
actual voted word, shift it back to the cube scale, and return both the
existence flag and every occupied output bit. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def answer (p:Problem):Word:=Files.pair [(last_ p).seen] (mask (p.w+1) (FieldOrder.number p))
theorem count_file:TraceClock.Runs header answer (fun p=>Q p*Q p):=by
  let saved:=fun p:Problem=>Files.pair (ballot p) (header p)
  let flag:=fun p:Problem=>[(last_ p).seen];let vote:=fun p:Problem=>mask (k p+1) (last_ p).candidate
  have h:=snd_ ballot header;have b:=fst_ ballot header
  have w:Prints saved (fun p=>tally p.w):=h.second.first
  have count_:Prints saved (fun p=>mask (p.w+1) (FieldOrder.number p)):=Scale.file k Problem.w
    (fun p=>(last_ p).candidate) (fun p=>(bounds (values p) (Q p) (Q p) (limited p)).2.2)
    (h.then_ degree_file) w (b.then_ (snd_ flag vote))
  have final_:Prints saved answer:=(b.then_ (fst_ flag vote)).both count_
  have positive (p:Problem):0<Q p*Q p:=by dsimp only [Q];positivity
  apply TraceClock.around positive (copy header) all_slices final_ 5 1
  intro p;have:=k_room p
  simp only [ballot,NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_nil,size,pow_one];omega
end Paper7.NormalBarrier.BinaryModulus.Physical.Voting
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.count_file

