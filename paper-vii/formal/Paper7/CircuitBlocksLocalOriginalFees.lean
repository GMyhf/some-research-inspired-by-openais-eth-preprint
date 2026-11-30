import Paper7.CircuitBlocksLocalRequestPrinter
import Paper7.QuadraticVerifierPhysicalRelayBounded

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def bareQuery (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):List Bool:=Fields.unary b++query O p j o Y

theorem query_size (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (labels:b≤w+g):
    let S:=(Code.write (circuit p o)).length;let I:=interfaces O p
    (bareQuery O p j o Y).length+1≤16*(S+w+I+1)^2:=by
  let S:=(Code.write (circuit p o)).length;let B:=Code.width w g;let I:=interfaces O p;let n:=S+w+I+1
  have small: (Emit.bare O p o).length≤12*n^2:=by
    obtain ⟨a,d⟩:=Emit.original_size O p o Emit.dark Emit.dark labels;exact a.trans d
  have len:(bareQuery O p j o Y).length=(Emit.bare O p o).length+(B+arity O p j):=by
    simp only [bareQuery,query,Emit.bare,List.length_append,Code.field_length,List.length_ofFn,B];omega
  have sz:S=g*(6+2*B)+4*B+1:=Code.size (circuit p o)
  have gs:g≤g*(6+2*B):=Nat.le_mul_of_pos_right _ (by omega)
  have ar:arity O p j≤w+g:=Ordinal.bound _ _
  have root:n=S+w+I+1:=rfl;have pos:0<n:=by omega
  have sq:n≤n^2:=by rw [pow_two];exact Nat.le_mul_of_pos_right _ pos
  change (bareQuery O p j o Y).length+1≤16*n^2;omega

theorem relay_fee (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (labels:b≤w+g):
    Relay.Loader.cost (events O p j o Y)≤64*((query O p j o Y).length+1)^6:=by
  let Q:=query O p j o Y;let B:=Q.length+1;let v:=knobs w g b (Code.width w g) j.val (hidden O p j)
  let c:=PackedReplay.code B 6 v
  have nz:0<B:=Nat.zero_lt_succ _;have cap:c<B^6:=PackedReplay.code_bound B nz 6 v (small_parameters O p j o Y labels)
  have r:B≤B^6:=by calc B=B^1:=by simp
                         _≤B^6:=Nat.pow_le_pow_right nz (by decide)
  have wi:w<B:=small_parameters O p j o Y labels 0
  have qr:Q.length+1=B:=rfl
  have len:(seed w Q).length=(w+1)+2+(w+1)+Q.length:=by rw [seed,List.length_append,List.length_append,header_length,List.length_replicate]
  have count_:(events O p j o Y).length=B+(c+(seed w Q).length):=by
    change (request B c (seed w Q)).length=_;simp [request]
  change 4*(events O p j o Y).length+2≤64*B^6;omega

theorem original_printer:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D a f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),b≤w+g→
      f (Fields.word (bareQuery O p j o Y))=Fields.word (Relay.binary (events O p j o Y)):=by
  obtain ⟨D,a,f,C,e,first,parsed⟩:=Emit.normalize
  obtain ⟨V,b,g,K,d,next,named_⟩:=named_query
  obtain ⟨T,y,s,G,i,last,body⟩:=request_printer
  obtain ⟨J,l,combined⟩:=PermissionExposedPairFilter.compose_poly first next
  obtain ⟨A,r,all_⟩:=PermissionExposedPairFilter.compose_poly combined last
  refine ⟨call (call D a V) (slot a b) T,slot (slot a b) y,s∘(g∘f),A,r,all_,?_⟩;intro w t k O p j o Y fit
  have start:=parsed O p o (Code.field (Code.width w t) j.val++List.ofFn Y)
  change f (Fields.word (bareQuery O p j o Y))=Emit.withNumbers w t k (query O p j o Y) at start
  simp only [Function.comp_apply,start,named_ O p j o Y fit,body O p j o Y fit]

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.original_printer
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.relay_fee

