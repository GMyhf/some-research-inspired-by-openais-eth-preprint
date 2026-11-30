import Paper7.NativeBivariateD2Entry

/-! The original local coefficient evaluator is invoked for every actual
port assignment. Its true elapsed time occurs once, after a polynomial
bound that depends only on the source and declared coefficient heights. -/
noncomputable section
namespace Paper7.NativeBivariateD2
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def atPort (p:Problem) (σ:Fin p.x.g.E→Bool) (i:Fin p.x.count):Job:=⟨p,i,p.x.spins σ i⟩

def Correct (D:Decider) (o:Fin D.k) (p:Problem) (T W:ℕ):Prop:=
  ∀σ i,∃t≤T,FileCall.Returns D o (Fields.word (atPort p σ i).request)
    (Fields.word (atPort p σ i).response) t W

theorem port_size (p:Problem) (σ:Fin p.x.g.E→Bool) (i:Fin p.x.count):
    (p.x.spins σ i).length≤p.x.g.E:=by
  rw [←actual_port p.x 3 p.localValue σ i]
  exact SourceGraph.port_length _

theorem local_sizes:∃A e:ℕ,∀(p:Problem) (σ:Fin p.x.g.E→Bool) (i:Fin p.x.count),
    (atPort p σ i).request.length+(atPort p σ i).response.length≤A*(p.x.main+1)^e:=by
  obtain ⟨B,b,source⟩:=source_size
  have poly:PolyBound (fun n=>2*(B*(n+1)^b)+(2*(31*n+1)+n+1)+1+
      (2*(n+1)+n*n*(n+2)+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  refine ⟨A,e,?_⟩
  intro p σ i
  let n:=p.x.main
  let j:=atPort p σ i
  have edges:p.x.g.E≤n:=by unfold n Given.main NativeAlgebraD2.Given.main NativeAlgebraD2.Given.count;omega
  have vertices:p.x.count≤n:=by unfold n Given.main NativeAlgebraD2.Given.main NativeAlgebraD2.Given.count Given.count;omega
  have degree:p.x.n+1≤n:=by unfold n Given.main NativeAlgebraD2.Given.main NativeAlgebraD2.Given.count;omega
  have ell:p.x.ell≤n:=by unfold n Given.main;omega
  have total:(∑a,p.x.bounds a)≤n:=by unfold n Given.main NativeAlgebraD2.Given.main NativeAlgebraD2.Given.count;omega
  have bound:p.x.bounds i≤n:=
    (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans total
  have ports:j.bits.length≤n:=(port_size p σ i).trans edges
  have request:j.request.length≤2*(B*(n+1)^b)+(2*(31*n+1)+n+1)+1:=by
    simp only [Job.request,NativeDfsLeaf.Product.pair_size,CircuitEncoding.Code.field_length]
    have raw:=source p.x
    change p.x.source.length≤B*(n+1)^b at raw
    change 2*p.x.source.length+(2*(7*p.x.count+24*p.x.g.E+1)+j.bits.length+1)+1≤_
    omega
  have response:j.response.length≤2*(n+1)+n*n*(n+2)+1:=by
    change (pair (tally (p.x.bounds i+1))
      (NativeMonicHorner.dataFile (p.x.bounds i+2) ((p.x.n+1)*p.x.ell) j.coeff)).length≤_
    rw [NativeDfsLeaf.Product.pair_size,NativeMonicHorner.dataFile_length]
    simp only [tally,List.length_replicate]
    have arr:=(Nat.mul_le_mul (Nat.mul_le_mul degree ell) (Nat.add_le_add_right bound 2))
    omega
  exact (Nat.add_le_add request response).trans (pay n)

theorem entries_machine (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀(p:Problem) (T W:ℕ),Correct D o p T W→
      let P:=A*(p.x.main+1)^e
      ∀q:ℕ,∀prime:q.Prime,
        OriginalEntries ⟨p.x.g,q,p.x.source⟩ p.sign p.magnitude prime Z z
          (p.x.localBits+2) (P+T) (P+W):=by
  obtain ⟨Z,z,K,k,exec⟩:=local_evaluator D o
  obtain ⟨B,b,bytes⟩:=local_sizes
  have poly:PolyBound (fun n=>K*(B*(n+1)^b+1)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  refine ⟨Z,z,A,e,?_⟩
  intro p T W right
  dsimp only
  intro q prime σ i
  let j:=atPort p σ i
  let v:=visit ⟨p.x.g,q,p.x.source⟩ p.sign p.magnitude prime σ i
  have spins:v.spins=j.bits:=actual_port p.x q (entries p.sign p.magnitude) σ i
  have requested:Leaf.oldRequest v=j.request:=
    congrArg (fun bs=>pair p.x.source (pair
      (CircuitEncoding.Code.field (NativeDfsNetwork.Directory.Creation.originWidth p.x.count p.x.g.E) i.val) bs)) spins
  have answered:Leaf.signed v=j.answer:=by
    exact congrArg (fun bs=>p.sign i bs::p.magnitude i bs) spins
  change (Leaf.signed v).length≤p.x.localBits+2 ∧ _
  rw [answered]
  constructor
  · change ((BitStream.low (p.x.localBits+1) (p.localValue i j.bits).natAbs []).reverse).length+1≤_
    rw [List.length_reverse,BitStream.low_length,List.length_nil]
  · obtain ⟨t,ht,run⟩:=right σ i
    obtain ⟨u,hu,done⟩:=exec j t W run
    have bnd:K*(j.request.length+j.response.length+1)^k≤A*(p.x.main+1)^e:=
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (bytes p σ i) 1) k)).trans (pay p.x.main)
    refine ⟨u,hu.trans (Nat.add_le_add bnd ht),?_⟩
    rw [requested]
    exact space_mono done (Nat.add_le_add_right bnd W)

end Paper7.NativeBivariateD2
#print axioms Paper7.NativeBivariateD2.entries_machine
