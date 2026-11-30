import Paper7.CircuitBlocksBoundaryPrefix
import Paper7.CircuitBlocksBoundaryHeaderRead
import Paper7.CircuitLanguageResidueSegments

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.GateQueries

def original (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool):List Bool:=
  Fields.unary b++input O p o Y X

structure Header (m:ℤ→Bool) (N w g b bw:ℕ) (xs:List Bool):Prop where
  size:N=b+1+xs.length
  partition:ResidueHeaders.Header m 0 b
  gateWidth:ResidueHeaders.Header m (b+1) bw
  inputs:view m (b+1+(bw+1)) bw=Code.field bw w
  gates:view m (b+1+(bw+1)+bw) bw=Code.field bw g
  payload:view m (b+1) xs.length=xs
  data:w+g≤N
  prefix_:b+1+(bw+1)+bw+bw≤N

theorem from_bytes (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool)
    (m:ℤ→Bool) (old:agree (original O p o Y X).length m (memory (original O p o Y X))):
    Header m (original O p o Y X).length w g b (Code.width w g) (input O p o Y X):=by
  let W:=Code.width w g;let xs:=input O p o Y X;let C:=circuit p o;let u:=Fields.unary b
  let tail_:=Code.block W C.table++(Code.field W (Code.address C.output)++(fields W (ownerName O) (w+g)++choices Y X))
  let ls:List (List Bool):=[u,Fields.unary W,Code.field W w,Code.field W g,tail_]
  have spell:ls.flatten=original O p o Y X:=by simp [ls,u,tail_,W,C,original,input,sourceFile,Fields.unary,Code.write,circuit,List.append_assoc]
  let N:=(original O p o Y X).length
  have win:view m 0 N=original O p o Y X:=(view_stable 0 _ N _ _ old (by omega)).trans (memory_view _)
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
  have extra:(w+g)*W≤xs.length:=by change (w+g)*W≤((Code.write C++fields W (ownerName O) (w+g))++choices Y X).length;rw [List.length_append,List.length_append,fields_length];omega
  refine ⟨len,parsed.1,parsed.2.1,parsed.2.2.1,parsed.2.2.2.1,payload.2,?_,?_⟩
  · change w+g≤N;omega
  · change _≤(original O p o Y X).length;omega

def powerBase (N:Term k):=(N.plus N).plus (.constant 2)
theorem power_base (N:Term k) (v:Fin k→ℕ):(powerBase N).eval v=N.eval v+N.eval v+2:=rfl

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.from_bytes

