import Paper7.CircuitBlocksSupportValues

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Support
open Source Emit Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Files.Prints

abbrev source:Given→Files.Word:=Hybrid.Given.source
def budget (x:Given):ℕ:=x.p.M+1
def task (x:Given):=container (budget x) x.p.data x.source
def request (x:Given):Files.Word:=Batch.Measured.bare (task x)
def outputFile (x:Given):Files.Word:=NativeCRTIntegerFile.file (budget x) (count x:ℤ)

theorem full_request:Prints source request:=by
  let src:=source
  have par (i:Fin 5):Prints src (fun x=>tally (x.p.env i)):=
    Hybrid.original_partition.then_ ((Deployment.parameter i).reindex Hybrid.Given.p)
  have members:Prints src (fun x=>tally (total x.p.O x.p.P)):=
    Hybrid.original_partition.then_ ((stat_file false).reindex Hybrid.Given.p)
  have links:Prints src (fun x=>tally (linkCount x.p.O x.p.P)):=
    Hybrid.original_partition.then_ ((stat_file true).reindex Hybrid.Given.p)
  have r:Prints src (fun x=>tally x.p.R):=unary_add members links
  have l:Prints src (fun x=>tally x.p.L):=unary_add (par 3) members
  have edges:Prints src (fun x=>tally x.p.M):=
    (unary_add r r).congr (fun x=>congrArg tally (by change x.p.R+x.p.R=x.p.R*2;omega))
  have data:Prints src (fun x=>x.p.data.raw):=
    Hybrid.original_partition.then_ (edges_file.reindex Hybrid.Given.p)
  have payload:Prints src (fun x=>(task x).raw):=data.both (copy src)
  apply Files.frame src (by decide:5≤252) (fun x=>Batch.Measured.params_ (task x)) _ _ payload
  intro i;fin_cases i
  · exact edges.successor
  · exact edges
  · exact l
  · exact r
  · exact payload.length_

theorem original_length (x:Given):x.source.length≤26*(x.main+1)^2:=by
  have small:=original_size x.p.O x.p.P x.p.output Emit.dark Emit.dark x.p.labels
  have old:x.p.original.length≤12*(x.p.main+1)^2:=small.1.trans small.2
  have grow:x.p.main≤x.main:=Nat.le_add_right ..
  have old':x.p.original.length≤12*(x.main+1)^2:=
    old.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right grow 1) 2))
  have data:x.evidence.length≤x.main:=Nat.le_add_left ..
  change (pair x.p.original x.evidence).length≤_
  rw [NativeDfsLeaf.Product.pair_size]
  nlinarith [sq_nonneg (x.main:ℤ)]

theorem source_size:∃A e:ℕ,∀x:Given,x.source.length+(request x).length≤A*(x.main+1)^e:=by
  obtain ⟨B,b,normal⟩:=full_request.size_bound
  have p:PolyBound (fun n=>26*(n+1)^2+B*(26*(n+1)^2+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,size_⟩:=p
  refine ⟨A,e,?_⟩;intro x
  have small:=original_length x
  exact (Nat.add_le_add small ((normal x).trans (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) b)))).trans (size_ x.main)

end Paper7.CircuitBlocks.Boundary.Deployment.Support
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.full_request
