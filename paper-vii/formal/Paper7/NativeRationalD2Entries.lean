import Paper7.NativeRationalD2Entry

/-! Charge the original numerator/denominator evaluator once per actual
D2 port request. Both its original request and the returned creation-width
fields are bounded without using the local time T or workspace W. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def atPort (p:Problem) (σ:Fin p.x.g.E→Bool) (i:Fin p.x.count):Job:=⟨p,i,p.x.spins σ i⟩

def Correct (L:Decider) (o:Fin L.k) (p:Problem) (T W:ℕ):Prop:=
  ∀σ i,∃t≤T,FileCall.Returns L o (Fields.word (atPort p σ i).request) (Fields.word (atPort p σ i).response) t W

theorem local_sizes:∃A e:ℕ,∀(p:Problem) (σ:Fin p.x.g.E→Bool) (i:Fin p.x.count),
    (atPort p σ i).old.length+(atPort p σ i).response.length≤A*(p.x.main+1)^e:=by
  obtain ⟨B,b,source⟩:=source_size
  have poly:PolyBound (fun n=>2*(B*(n+1)^b)+(2*(31*n+1)+n+1)+1+(3*(n+2)+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,?_⟩
  intro p σ i
  let j:=atPort p σ i;let n:=p.x.main
  have edges:p.x.g.E≤n:=by unfold n Given.main Given.coreSize;omega
  have vertices:p.x.count≤n:=by unfold n Given.main Given.coreSize;omega
  have bounds:p.x.bounds i≤p.x.H:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have small:j.b≤n:=by change p.x.bounds i≤_;unfold n Given.main Given.coreSize;omega
  have ports:j.bits.length≤n:=by
    change (p.x.spins σ i).length≤n;rw [←actual_port p.x 3 p.integer σ i];exact (SourceGraph.port_length _).trans edges
  have input:j.old.length≤2*(B*(n+1)^b)+(2*(31*n+1)+n+1)+1:=by
    simp only [Job.old,Job.ports,NativeDfsLeaf.Product.pair_size,CircuitEncoding.Code.field_length]
    have h:p.x.source.length≤B*(n+1)^b:=source p.x
    change 2*p.x.source.length+(2*(7*p.x.count+24*p.x.g.E+1)+j.bits.length+1)+1≤_;omega
  have output:j.response.length≤3*(n+2)+1:=by
    simp only [Job.response,Job.first,Job.second,NativeDfsLeaf.Product.pair_size,NativeBinary.encode_length,
      BitStream.low_length,List.length_nil,Nat.add_zero];omega
  exact (Nat.add_le_add input output).trans (pay n)

theorem entries_machine (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀(p:Problem) (T W:ℕ),Correct D o p T W→
      let P:=A*(p.x.main+1)^e
      ∀q:ℕ,∀prime:q.Prime,OriginalEntries ⟨p.x.g,q,p.x.source⟩ p.sign p.magnitude prime Z z (p.x.P+1) (P+T) (P+W):=by
  obtain ⟨Z,z,K,k,exec⟩:=local_evaluator D o
  obtain ⟨B,b,bytes⟩:=local_sizes
  have poly:PolyBound (fun n=>K*(B*(n+1)^b+1)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,z,A,e,?_⟩
  intro p T W right;dsimp only;intro q prime σ i
  let j:=atPort p σ i;let v:=visit ⟨p.x.g,q,p.x.source⟩ p.sign p.magnitude prime σ i
  have spins:v.spins=j.bits:=actual_port p.x q (entries p.sign p.magnitude) σ i
  have requested:Leaf.oldRequest v=j.old:=congrArg (fun bs=>pair p.x.source (pair
    (CircuitEncoding.Code.field (NativeDfsNetwork.Directory.Creation.originWidth p.x.count p.x.g.E) i.val) bs)) spins
  have answered:Leaf.signed v=j.answer:=congrArg (fun bs=>p.sign i bs::p.magnitude i bs) spins
  change (Leaf.signed v).length≤p.x.P+1 ∧ _;rw [answered];constructor
  · change ((BitStream.low p.x.P (p.word i j.bits).val []).reverse).length+1≤_
    simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero,le_refl]
  · obtain ⟨t,ht,run⟩:=right σ i
    obtain ⟨u,hu,done⟩:=exec j t W run
    have allowed:K*(j.old.length+j.response.length+1)^k≤A*(p.x.main+1)^e:=
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (bytes p σ i) 1) k)).trans (pay p.x.main)
    refine ⟨u,hu.trans (Nat.add_le_add allowed ht),?_⟩
    rw [requested];exact space_mono done (Nat.add_le_add_right allowed W)

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.entries_machine
