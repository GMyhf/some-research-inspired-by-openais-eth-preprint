import Paper7.CircuitBlocksBoundaryRowPlan
import Paper7.NativeMomentSource

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary 
open NativePhysicalSlots.File WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.GateQueries

def signRow (Y X:Fin M→Bool) (j:ℕ):List Bool:=[bitAt Y j,bitAt X j]
def choices (Y X:Fin M→Bool):List Bool:=NativeMoment.blocks M (signRow Y X)
def input (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool):List Bool:=sourceFile O p o++choices Y X

theorem choice_size (Y X:Fin M→Bool):(choices Y X).length=M*2:=NativeMoment.blocks_length 2 M _ (fun _=>rfl)
theorem source_prefix (xs ys:List Bool):agree xs.length (memory (xs++ys)) (memory xs):=by
  intro i hi
  calc
    memory (xs++ys) i = (xs++ys)[i]'(by rw [List.length_append];omega) := memory_at _ ⟨i,by rw [List.length_append];omega⟩
    _ = xs[i] := List.getElem_append_left hi
    _ = memory xs i := (memory_at xs ⟨i,hi⟩).symm

theorem given_bytes (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool):
    let xs:=sourceFile O p o;let m:=memory (input O p o Y X)
    agree xs.length m (memory xs) ∧ ∀i:Fin (wires O p*2),view m (xs.length+i.val*2) 2=[Y i,X i]:=by
  let xs:=sourceFile O p o;let m:=memory (input O p o Y X)
  obtain ⟨_,tail_⟩:=view_split m 0 xs (choices Y X) (memory_view _)
  rw [Nat.zero_add] at tail_
  refine ⟨source_prefix xs (choices Y X),?_⟩;intro i
  have hit:=NativeMoment.blocks_field 2 (wires O p*2) xs.length i.val (signRow Y X) (fun _=>rfl) m i.isLt tail_
  simpa only [Nat.mul_comm 2 i.val,signRow,bitAt,dif_pos i.isLt] using hit

theorem input_bound (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool):
    (input O p o Y X).length≤(sourceFile O p o).length+8*((w+g)*b):=by
  have a:=edge_count O p;rw [←pin_count] at a;have cap:total O p≤(w+g)*b:=(sizes O p).1
  rw [input,List.length_append,choice_size];omega

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.given_bytes

