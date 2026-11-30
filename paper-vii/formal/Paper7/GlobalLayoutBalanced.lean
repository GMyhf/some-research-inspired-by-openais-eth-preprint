import Paper7.GlobalLayoutOneOrdinaryCall

/-! The same decoder works simultaneously on the whole dependent set
of legal responses. With any fixed polynomial public response budget,
its elapsed bit time and workspace are polynomial in the requester's
original input length. -/
noncomputable section
namespace Paper7.GlobalLayout.OneOrdinaryCall
open SignedSource Multivalued NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw

abbrev ReplyFor (q:Input→Job):=(x:Input)×{r:Record//subject r=q x}
def packet {q:Input→Job} (z:ReplyFor q):Files.Word:=pair (Fields.bits z.1) (file z.2.val)
def desired (F:Input→ℕ) {q:Input→Job} (z:ReplyFor q):Files.Word:=Fields.natField (F z.1)
def UniformSingle (F:Input→ℕ):Prop:=∃q:Input→Job,Prints Fields.bits (SignedSource.source∘q) ∧
  Prints (packet (q:=q)) (desired F)

theorem every {F:Input→ℕ} (sharp:SharpP F):UniformSingle F:=by
  obtain ⟨V,c,d,same⟩:=sharp
  by_cases hc:0<c
  · let q:=query V c d hc
    let inp:=fun z:ReplyFor q=>z.1
    let response:=fun z:ReplyFor q=>z.2.val
    let src:=packet (q:=q)
    have queryBits:Prints Fields.bits (SignedSource.source∘q):=source V c d hc
    refine ⟨q,queryBits,?_⟩
    have prepare:Prints src (raw∘response):=by
      apply (((copy src).first.then_ (queryBits.reindex inp)).both (copy src).second).congr
      intro z
      exact congrArg (fun j=>pair (SignedSource.source j) (file z.2.val)) z.2.property.symm
    apply (prepare.then_ (decoder.reindex response)).congr
    intro z;exact congrArg Fields.natField ((congrArg count_ z.2.property).trans ((count V c d hc z.1).trans (same z.1).symm))
  · have h:c=0:=by omega
    subst c;let q:=query V 1 d (by decide);refine ⟨q,source V 1 d (by decide),?_⟩
    apply ((copy (packet (q:=q))).first.then_ ((CNFRoot.zero_fp V d).reindex Sigma.fst)).congr
    intro z;exact congrArg Fields.natField (same z.1).symm

theorem public_clock {F:Input→ℕ} (sharp:SharpP F) (U:ℕ→ℕ) (budget:PolyBound U):
    ∃q:Input→Job,Prints Fields.bits (SignedSource.source∘q) ∧
      ∃D:Decider,∃o:Fin D.k,∃C d:ℕ,∀z:ReplyFor q,
        (file z.2.val).length≤U (SignedSource.source (q z.1)).length→
        let P:=C*(z.1.1+1)^d
        ∃t≤P,FileCall.Returns D o (Fields.word (packet z)) (Fields.word (desired F z)) t P:=by
  obtain ⟨q,make,read_⟩:=every sharp
  obtain ⟨A,a,requestBound⟩:=make.size_bound
  obtain ⟨B,b,replyBound⟩:=budget
  have machine:=read_.computes
  unfold Computes at machine
  obtain ⟨D,o,H,h,actual⟩:=machine
  let first:=fun n:ℕ=>A*(n+1)^a
  let second:=fun n:ℕ=>B*(first n+1)^b
  let bytes:=fun n:ℕ=>2*n+second n+2
  have pf:PolyBound first:=⟨A,a,fun _=>le_rfl⟩
  have ps:PolyBound second:=(PolyBound.constant B).mul ((pf.add (PolyBound.constant 1)).pow b)
  have pb:PolyBound bytes:=((((PolyBound.constant 2).mul PolyBound.identity).add ps).add (PolyBound.constant 2))
  obtain ⟨C,d,finalBound⟩:=(PolyBound.constant H).mul (pb.pow h)
  refine ⟨q,make,D,o,C,d,?_⟩
  intro z legal
  let n:=z.1.1
  have inSize:(Fields.bits z.1).length=n:=List.length_ofFn
  have qsize:(SignedSource.source (q z.1)).length≤first n:=by
    have bound:=requestBound z.1;change _≤A*((Fields.bits z.1).length+1)^a at bound;rw [inSize] at bound;exact bound
  have rsize:(file z.2.val).length≤second n:=
    (legal.trans (replyBound _)).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right qsize 1) _))
  have size:(packet z).length+1≤bytes n:=by
    rw [packet,NativeDfsLeaf.Product.pair_size,inSize];change 2*n+_+1+1≤2*n+second n+2;omega
  have total:H*((packet z).length+1)^h≤C*(n+1)^d:=
    (Nat.mul_le_mul_left H (Nat.pow_le_pow_left size h)).trans (finalBound n)
  obtain ⟨t,ht,run⟩:=actual z
  exact ⟨t,ht.trans total,space_mono run total⟩

end Paper7.GlobalLayout.OneOrdinaryCall
#print axioms Paper7.GlobalLayout.OneOrdinaryCall.every
#print axioms Paper7.GlobalLayout.OneOrdinaryCall.public_clock
