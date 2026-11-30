import Paper7.CircuitBlocksBoundaryRawMachine

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.GateQueries

theorem general_header (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (tail:List Bool)
    (m:ℤ→Bool) (old:agree ((Fields.unary b++(sourceFile O p o++tail))).length m (memory ((Fields.unary b++(sourceFile O p o++tail))))):
    Header m ((Fields.unary b++(sourceFile O p o++tail))).length w g b (Code.width w g) ((sourceFile O p o++tail)):=by
  let W:=Code.width w g;let xs:=(sourceFile O p o++tail);let C:=circuit p o;let u:=Fields.unary b
  let tail_:=Code.block W C.table++(Code.field W (Code.address C.output)++(fields W (ownerName O) (w+g)++tail))
  let ls:List (List Bool):=[u,Fields.unary W,Code.field W w,Code.field W g,tail_]
  have spell:ls.flatten=(Fields.unary b++(sourceFile O p o++tail)):=by simp [ls,u,tail_,W,C,sourceFile,Fields.unary,Code.write,circuit,List.append_assoc]
  let N:=((Fields.unary b++(sourceFile O p o++tail))).length
  have win:view m 0 N=(Fields.unary b++(sourceFile O p o++tail)):=(view_stable 0 _ N _ _ old (by omega)).trans (memory_view _)
  have parsed:=ResidueSegments.separated m 0 ls (by rw [spell];exact win)
  simp only [ls,u,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at parsed
  have ulen:u.length=b+1:=ResidueSegments.unary_length _
  have len:N=b+1+xs.length:=by change (u++xs).length=_;rw [List.length_append,ulen]
  have payload:=view_split m 0 u xs win
  rw [Nat.zero_add,ulen] at payload
  have tl:ls.flatten.length=(b+1)+(W+1)+W+W+tail_.length:=by simp [ls,u,ResidueSegments.unary_length,Code.field_length];omega
  rw [spell] at tl
  have width:0<W:=Nat.succ_pos _
  have slots:w+g≤(w+g)*W:=Nat.le_mul_of_pos_right _ width
  have extra:(w+g)*W≤xs.length:=by change (w+g)*W≤((Code.write C++fields W (ownerName O) (w+g))++tail).length;rw [List.length_append,List.length_append,fields_length];omega
  refine ⟨len,parsed.1,parsed.2.1,parsed.2.2.1,parsed.2.2.2.1,payload.2,?_,?_⟩
  · change w+g≤N;omega
  · change _≤((Fields.unary b++(sourceFile O p o++tail))).length;omega


def bare (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g):=Fields.unary b++sourceFile O p o

theorem original_size (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool) (labels:b≤w+g):
    let S:=(Code.write (circuit p o)).length;let I:=interfaces O p
    (bare O p o).length≤(original O p o Y X).length ∧ (original O p o Y X).length≤12*(S+w+I+1)^2:=by
  let S:=(Code.write (circuit p o)).length;let W:=Code.width w g;let I:=interfaces O p;let n:=S+w+I+1
  have length_:S=g*(6+2*W)+4*W+1:=Code.size (circuit p o)
  have gate_:g≤g*(6+2*W):=Nat.le_mul_of_pos_right _ (by omega)
  have full_:(original O p o Y X).length=b+1+(S+(w+g)*W)+(wires O p*2)*2:=by
    simp only [original,input,sourceFile,List.length_append,ResidueSegments.unary_length,fields_length,choice_size,S,W];omega
  have smaller:(bare O p o).length=b+1+(S+(w+g)*W):=by
    simp only [bare,sourceFile,List.length_append,ResidueSegments.unary_length,fields_length,S,W]
  have vertices_:w+g≤n:=by dsimp only [n];omega
  have bits_:W≤n:=by dsimp only [n];omega
  have owners: (w+g)*W≤n*n:=Nat.mul_le_mul vertices_ bits_
  have linear:n≤n*n:=Nat.le_mul_of_pos_right _ (by dsimp [n];omega)
  have mass:wires O p*2≤4*I:=edge_count O p
  dsimp only;rw [full_,smaller]
  constructor
  · omega
  · change _≤12*n^2;rw [pow_two];have nz:n=S+w+I+1:=rfl;omega

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.original_size

