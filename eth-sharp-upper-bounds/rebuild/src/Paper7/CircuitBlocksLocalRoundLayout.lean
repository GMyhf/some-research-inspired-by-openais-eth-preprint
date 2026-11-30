import Paper7.CircuitBlocksLocalGateCheck

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

structure TestArea (α:Type) where
  positions:IndexFile α
  primary:α
  gates:α
  values:α
  labels:α
  result:α
  pointer:α

def sites (N W G K B:Term k):TestArea (Term k):=
  let U:=unitCount W G;let r:=layout U W (start N W G K);let xs:=(r.top.plus U).plus W
  let d:=xs.plus W;let st:=afterGrid d G (stepWidth B);let labels_:=st.plus ((.constant 6:Term k).times G)
  ⟨r,xs,d,st,labels_,labels_.plus U,afterGrid (startOf B) G (stepWidth B)⟩

def testProgram (N W G K B J row mask:Term k):Family k:=
  let U:=unitCount W G;let e:=sites N W G K B;let r:=e.positions
  .seq (setup N W G K B J) (.seq (placeData U W r.hosts row mask)
    (.seq (executeGates W G B (startOf B) r.hosts r.top e.primary e.gates)
      (check W G B e.pointer r.hosts r.marks r.top e.values e.labels)))

structure Limit (N u w g B h a top xs dst st last result ptr:ℕ):Prop where
  prefix_:N≤h
  hidden:h+u≤a
  names:a+u≤top
  inputs:xs=top+u+w
  gates:dst=xs+w
  stack:st=dst+g*(6+2*B)
  check:last=st+6*g
  result_:result=last+u
  ptr_:ptr=header w g+g*(6+2*B)

theorem limits (N W G K B:Term k) (v:Fin k→ℕ) (w g b:ℕ)
    (wi:W.eval v=w) (gs:G.eval v=g) (_bs:K.eval v=b) (bw:B.eval v=Code.width w g):
    let t:=sites N W G K B;let r:=t.positions
    Limit (N.eval v) (w+g) w g (B.eval v) (r.hosts.eval v) (r.marks.eval v) (r.top.eval v)
      (t.primary.eval v) (t.gates.eval v) (t.values.eval v) (t.labels.eval v) (t.result.eval v) (t.pointer.eval v):=by
  let U:=unitCount W G;let h:=start N W G K;let r:=layout U W h;let s:=sites N W G K B
  have u:U.eval v=w+g:=congrArg₂ Nat.add wi gs
  have pre:N.eval v≤h.eval v:=by
    change _≤(afterGrid (afterGrid (afterGrid (afterGrid N U K) G U) U K) U K).eval v
    rw [after_value,after_value,after_value,after_value];omega
  have hu:h.eval v+(w+g)=r.marks.eval v:=(congrArg (h.eval v+·) u).symm
  have z:r.secrets.eval v=r.marks.eval v+(w+g):=congrArg (r.marks.eval v+·) u
  have pr:r.ports.eval v=r.secrets.eval v+w:=congrArg (r.secrets.eval v+·) wi
  have hr:r.masks.eval v=r.ports.eval v+(w+g+1)*(w+g+1):=by change (endRank r.ports U).eval v=_;rw [rank_end,u]
  have lim:r.top.eval v=r.masks.eval v+(w+1)*(w+1):=by change (endRank r.masks W).eval v=_;rw [rank_end,wi]
  have xs:s.primary.eval v=r.top.eval v+(w+g)+w:=by change r.top.eval v+U.eval v+W.eval v=_;rw [u,wi]
  have d:s.gates.eval v=s.primary.eval v+w:=congrArg (s.primary.eval v+·) wi
  have st:s.values.eval v=s.gates.eval v+g*(6+2*B.eval v):=by change (afterGrid s.gates G (stepWidth B)).eval v=_;rw [after_value,gs,stepWidth_value]
  have la:s.labels.eval v=s.values.eval v+6*g:=by change s.values.eval v+((.constant 6:Term k).times G).eval v=_;rw [Term.times_value,gs];rfl
  have ptr:s.pointer.eval v=header w g+g*(6+2*B.eval v):=by change (afterGrid (startOf B) G (stepWidth B)).eval v=_;rw [after_value,(position_values G B v gs bw).1,gs,stepWidth_value]
  exact ⟨pre,hu.le,by change r.marks.eval v+(w+g)≤r.top.eval v;omega,xs,d,st,la,congrArg (s.labels.eval v+·) u,ptr⟩

theorem supplied_source (G B:Term k) (v:Fin k→ℕ) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (m:ℤ→Bool)
    (gs:G.eval v=g) (bw:B.eval v=Code.width w g) (names:b≤2^Code.width w g) (raw:agree (sourceFile O p o).length m (memory (sourceFile O p o))):
    let from_:=(startOf B).eval v;let ptr:=(afterGrid (startOf B) G (stepWidth B)).eval v
    view m from_ (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)) ∧
      ExplicitAddress.numeric m ptr (B.eval v)=w+o.val ∧ ptr+B.eval v≤(sourceFile O p o).length ∧ ptr=from_+g*(6+2*B.eval v):=by
  obtain ⟨file_,output,_,len⟩:=source_shape O p o names
  have start_:=(position_values G B v gs bw).1
  have space:header w g+g*(6+2*Code.width w g)+Code.width w g≤(sourceFile O p o).length:=by rw [len];unfold header bytes;omega
  dsimp only;rw [after_value,start_,stepWidth_value,gs,bw]
  exact ⟨(view_stable _ _ _ _ _ raw (by omega)).trans file_,(ExplicitStack.number_stable _ _ _ _ _ raw space).trans output,space,rfl⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.limits
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.supplied_source

