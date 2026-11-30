import Paper7.CircuitBlocksLocalRoundLayout

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

theorem tested (N W G K B J row mask:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g)
    (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool) (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (bw:B.eval v=Code.width w g)
    (id_:J.eval v=j.val) (fit:b≤2^Code.width w g) (source:(sourceFile O p o).length≤N.eval v)
    (rowFit:row.eval v+(w+g)≤N.eval v) (maskFit:mask.eval v+w≤N.eval v)
    (original:agree (sourceFile O p o).length m (memory (sourceFile O p o)))
    (ys:∀i:Fin (arity O p j),m (row.eval v+i.val:ℕ)=Y i) (bits:∀i:Fin (hidden O p j),m (mask.eval v+i.val:ℕ)=x i):
    let t:=sites N W G K B;let out:=rows 0 m ((testProgram N W G K B J row mask).rows v)
    out (t.result.eval v)=verdict O p j o Y x ∧ agree (N.eval v) out m:=by
  let U:=unitCount W G;let t:=sites N W G K B;let r:=t.positions
  let m1:=rows 0 m ((setup N W G K B J).rows v);let m2:=rows 0 m1 ((placeData U W r.hosts row mask).rows v)
  let m3:=rows 0 m2 ((executeGates W G B (startOf B) r.hosts r.top t.primary t.gates).rows v)
  let m4:=rows 0 m3 ((check W G B t.pointer r.hosts r.marks r.top t.values t.labels).rows v)
  have u:U.eval v=w+g:=congrArg₂ Nat.add wi gs
  have bounds:Limit (N.eval v) (w+g) w g (B.eval v) (r.hosts.eval v) (r.marks.eval v) (r.top.eval v) (t.primary.eval v) (t.gates.eval v)
      (t.values.eval v) (t.labels.eval v) (t.result.eval v) (t.pointer.eval v):=limits N W G K B v w g b wi gs bs bw
  rcases bounds with ⟨nh,ha,atop,xs,dst,st,la,res,_⟩
  obtain ⟨ar_,k1⟩:=original_indices N W G K B J v m O p o j wi gs bs bw id_ fit source original
  have ar:Indexed O p j m1 (r.hosts.eval v) (r.marks.eval v) (r.secrets.eval v) (r.ports.eval v) (r.masks.eval v):=ar_
  have arity_:arity O p j≤w+g:=Ordinal.bound _ _;have hidden_:hidden O p j≤w:=Ordinal.bound _ _
  obtain ⟨ch_,k2⟩:=placed U W r.hosts row mask v m1 O p j Y x wi u (show row.eval v+(w+g)≤r.top.eval v by omega)
    (show mask.eval v+w≤r.top.eval v by omega) (fun i=>(k1 _ (by have:=i.isLt;omega)).trans (ys i)) (fun i=>(k1 _ (by have:=i.isLt;omega)).trans (bits i)) ar
  have ch:Seats O p j Y x m2 (r.top.eval v) (t.primary.eval v):=ch_
  have keep2:agree (r.top.eval v) m2 m1:=k2
  have file2:agree (sourceFile O p o).length m2 (memory (sourceFile O p o)):=fun i hi=>(keep2 i (by omega)).trans ((k1 i (by omega)).trans (original i hi))
  obtain ⟨src2,_,space,ptr⟩:=supplied_source G B v O p o m2 gs bw fit file2
  have pt:t.pointer.eval v=(startOf B).eval v+g*(6+2*B.eval v):=ptr
  have fits:t.pointer.eval v+B.eval v≤(sourceFile O p o).length:=space
  have seen:=ar.home.keep (by omega : r.hosts.eval v+(w+g)≤r.top.eval v) keep2
  have capacity:w+g≤2^(B.eval v):=by rw [bw];have:=Code.room w g;omega
  obtain ⟨gate_,k3_⟩:=execution W G B (startOf B) r.hosts r.top t.primary t.gates v m2 O p j Y x wi gs capacity (by omega) (by omega) (by omega)
    (by omega) seen src2 ch
  have gate:∀i:Fin g,m3 (ExplicitFile.index_ (t.values.eval v) g i.val)=localValues O p j Y x i:=gate_
  have k3:agree (t.gates.eval v) m3 m2:=k3_
  have file3:agree (sourceFile O p o).length m3 (memory (sourceFile O p o)):=fun i hi=>(k3 i (by omega)).trans (file2 i hi)
  have outptr:ExplicitAddress.numeric m3 (t.pointer.eval v) (B.eval v)=w+o.val:=(supplied_source G B v O p o m3 gs bw fit file3).2.1
  obtain ⟨val,k4⟩:=checked W G B t.pointer r.hosts r.marks r.top t.values t.labels v m3 O p j o Y x wi gs outptr (by omega) (by omega) (by omega) (by omega) la.ge
    (seen.keep (by omega) k3) ((ar.ports.keep atop keep2).keep (by omega) k3)
    (fun i=>(k3 _ (by have:=i.isLt;omega)).trans (ch.exported (.inr i))) gate
  simp only [testProgram,Family.rows,rows_append];change m4 (t.result.eval v)=_ ∧ agree (N.eval v) m4 m
  exact ⟨val,fun i hi=>(k4 i (by omega)).trans ((k3 i (by omega)).trans ((keep2 i (by omega)).trans (k1 i hi)))⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.tested

