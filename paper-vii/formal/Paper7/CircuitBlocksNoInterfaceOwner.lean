import Paper7.CircuitBlocksNoInterface
import Paper7.CircuitBlocksLocalQueryName

namespace Paper7.CircuitBlocks.Boundary.NoInterface
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open Emit

def outAddress (G B:Term k):=afterGrid (startOf B) G (stepWidth B)
def ownersCell (G B addr:Term k):=(ownersAt G B).plus (addr.times B)
def ownerPlan (N G K B:Term k):Plan k:=
  let picked:=bindField (powerBase N) N (outAddress G B) B (interval (ownersCell G.up B.up index) B.up)
  .seq (.seq (many K true) (literal [false])) (.seq (interval (.constant 0) N) picked)

theorem fields_ (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g):
    let B:=Code.width w g;let a:=w+o.val;let m:=memory (sourceFile O p o)
    view m (header w g+g*(6+2*B)) B=Code.field B a ∧
      view m (bytes w g+a*B) B=Code.field B (O.gate o).val:=by
  let B:=Code.width w g;let C:=circuit p o;let m:=memory (sourceFile O p o)
  let h:=List.replicate B true++[false]++Code.field B w++Code.field B g
  let d:=Code.field B (Code.address C.output)
  have start_:h.length=header w g:=by simp [h,header,Code.field_length,B];omega
  have size_:(Code.write C).length=bytes w g:=Code.size C
  obtain ⟨h0,h1⟩:=view_split m 0 (Code.write C) (fields B (ownerName O) (w+g)) (memory_view (sourceFile O p o))
  have spelling:Code.write C=h++(Code.block B C.table++d):=by simp [C,h,d,B,Code.write,circuit,List.append_assoc]
  rw [spelling] at h0
  obtain ⟨_,last_⟩:=view_split m 0 h _ h0
  rw [Nat.zero_add,start_] at last_
  obtain ⟨_,output⟩:=view_split m (header w g) _ d last_
  rw [Code.block_length,show d.length=B from Code.field_length ..] at output
  refine ⟨output,?_⟩
  rw [Nat.zero_add,size_,fields_length] at h1
  have field_:=field_slices B (ownerName O) (w+g) m (bytes w g) h1 (w+o.val) (by have:=o.isLt;omega)
  have id_:ownerName O (w+o.val)=(O.gate o).val:=name_at O (.inr o)
  rwa [id_] at field_

theorem chosen_owner (N G K B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ) (O:Owners w g b)
    (p:Program (Gate (Fin w)) g) (o:Fin g) (labels:b≤w+g)
    (gs:G.eval v=g) (bs:K.eval v=b) (bw:B.eval v=Code.width w g) (sz:N.eval v=(sourceFile O p o).length)
    (limit:N.eval v+1≤U) (space:N.eval v≤cap)
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap)
    (keep:agree (N.eval v) m (memory (sourceFile O p o))):
    text_ U m cap (ownerPlan N G K B) v=(Emit.bare O p o++Code.field (Code.width w g) (O.gate o).val):=by
  let src:=sourceFile O p o;let W:=Code.width w g;let a:=w+o.val;let j:=O.gate o
  have wide:0<W:=Nat.succ_pos _
  have room:=Code.room w g
  have names:b≤2^W:=by change w+g+2<2^W at room;omega
  have len:src.length=bytes w g+(w+g)*W:=(source_shape O p o names).2.2.2
  have format:=position_values G B v gs bw
  have adr:(outAddress G B).eval v=header w g+g*(6+2*W):=by rw [outAddress,after_value,format.1,gs,stepWidth_value,bw]
  have after_:(outAddress G B).eval v+W=bytes w g:=by rw [adr];unfold header bytes W;omega
  have fit:a<w+g:=by dsimp [a];have:=o.isLt;omega
  have count:w+g≤(w+g)*W:=Nat.le_mul_of_pos_right _ wide
  have bound:B.eval v≤N.eval v:=by rw [bw,sz];change W≤src.length;rw [len];unfold bytes;omega
  have total_:w+g≤N.eval v:=by rw [sz];change _≤src.length;rw [len];omega
  have all_:view m 0 (N.eval v)=src:=(view_stable _ _ _ _ _ keep (by omega)).trans (by rw [sz];exact memory_view _)
  let body:=interval (ownersCell G.up B.up (index:Term (k+1))) B.up
  have oa:(outAddress G B).eval v+B.eval v≤N.eval v:=by rw [bw,after_,sz];change _≤src.length;rw [len];omega
  have outRead:view m ((outAddress G B).eval v) (B.eval v)=Code.field (B.eval v) a:=(view_stable _ _ _ _ _ keep oa).trans (by rw [adr,bw];exact (fields_ O p o).1)
  have met:=field_bind (powerBase N) N (outAddress G B) B body v m cap U a grid bound (fit.le.trans total_) limit (oa.trans space)
    (by rw [bw];change _<2^W;change w+g+2<2^W at room;omega) outRead
  let ext:=extend v a
  have dst:(ownersCell G.up B.up (index:Term (k+1))).eval ext=bytes w g+a*W:=by
    change (ownersAt G.up B.up).eval ext+((index:Term (k+1)).times B.up).eval ext=_
    rw [show (ownersAt G.up B.up).eval ext=bytes w g from (position_values _ _ ext ((Term.lifted ..).trans gs) ((Term.lifted ..).trans bw)).2,Term.times_value,index_value,Term.lifted,bw]
  have tail_:bytes w g+a*W+W≤N.eval v:=by
    rw [sz];change _≤src.length;rw [len,Nat.add_assoc]
    apply Nat.add_le_add_left;simpa only [Nat.succ_mul] using Nat.mul_le_mul_right W fit
  have selected:=interval_ (ownersCell G.up B.up index) B.up U ext m cap (by rw [Term.lifted];omega) (by rw [dst,Term.lifted,bw];omega)
  rw [dst,Term.lifted,bw] at selected
  have bytes_:view m (bytes w g+a*W) W=Code.field W j.val:=(view_stable _ _ _ _ _ keep tail_).trans (fields_ O p o).2
  rw [bytes_] at selected
  have pick:=met.trans selected
  have nbound:b≤U:=by omega
  rw [ownerPlan,text_,text_,text_,many_ _ _ _ _ _ _ (bs ▸ nbound),literal_,interval_ _ _ _ _ _ _ (by omega) (by change 0+N.eval v≤cap;omega),pick,show (Term.constant 0:Term k).eval v=0 from rfl,all_,bs]
  simp only [Emit.bare,Fields.unary,List.append_assoc];rfl

end Paper7.CircuitBlocks.Boundary.NoInterface
#print axioms Paper7.CircuitBlocks.Boundary.NoInterface.chosen_owner

