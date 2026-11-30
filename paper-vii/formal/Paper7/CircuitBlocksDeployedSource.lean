import Paper7.CircuitBlocksDeployedDimensions
/-! Starting only with the gate/ownership file, generate the compact
subdivided incidences and all fields of the one actual D2 source. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source Emit SharedCircuit TruthCNF NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open Monomial Monomial.SourceGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem parameter (i:Fin 5):Prints Partition.original (fun x=>tally (x.env i)):=by
  have pre:Prints Partition.original (fun x=>rawSource (by decide:5≤252) x.env (Source.sourceFile x.O x.P x.output)):=normalized
  exact pre.then_ (raw_field Partition.env _ (by decide:5≤252) i)

theorem unary_add {α:Type u} {src:α→Word} {a b:α→ℕ} (left:Prints src (fun x=>tally (a x))) (right:Prints src (fun x=>tally (b x))):
    Prints src (fun x=>tally (a x+b x)):=by
  apply (left.append right).congr;intro x;exact (List.replicate_add ..).symm

theorem edges_file:Prints Partition.original (fun x=>x.data.raw):=by
  obtain ⟨D,o,f,A,e,clk,done_⟩:=Emit.bare_geometry
  have inp:Prints Partition.original (fun x=>Fields.bits (Fields.word x.original)):=(copy _).congr (fun _=>(Fields.bits_word _).symm)
  apply inp.raw clk;intro x
  have output:=done_ x.O x.P x.output x.labels
  exact (congrArg Fields.bits output).trans (Fields.bits_word _)

def Partition.budget (x:Partition):=x.w+2
def Partition.task (x:Partition):=container x.budget x.data x.original
def Partition.request (x:Partition):=Batch.Measured.bare x.task

theorem full_request:Prints Partition.original Partition.request:=by
  let src:=Partition.original
  have members:Prints src (fun x=>tally (total x.O x.P)):=stat_file false
  have links:Prints src (fun x=>tally (linkCount x.O x.P)):=stat_file true
  have r:Prints src (fun x=>tally x.R):=unary_add members links
  have l:Prints src (fun x=>tally x.L):=unary_add (parameter 3) members
  have edges:Prints src (fun x=>tally x.M):=(unary_add r r).congr (fun x=>congrArg tally (by change x.R+x.R=x.R*2;omega))
  have payload:Prints src (fun x=>x.task.raw):=edges_file.both (copy _)
  apply Files.frame src (by decide:5≤252) (fun x=>Batch.Measured.params_ x.task) _ _ payload
  intro i;fin_cases i
  · exact (unary_add (parameter 1) (constant src (tally 2)))
  · exact edges
  · exact l
  · exact r
  · exact payload.length_

theorem source_size:∃A e:ℕ,∀x:Partition,x.original.length+x.request.length≤A*(x.main+1)^e:=by
  obtain ⟨B,b,normal⟩:=full_request.size_bound
  have p:PolyBound (fun n=>12*(n+1)^2+B*(12*(n+1)^2+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,size_⟩:=p;refine ⟨A,e,?_⟩;intro x
  have small:=original_size x.O x.P x.output Emit.dark Emit.dark x.labels
  have base:x.original.length≤12*(x.main+1)^2:=small.1.trans small.2
  exact (Nat.add_le_add base ((normal x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right base 1) b)))).trans (size_ x.main)

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.full_request
