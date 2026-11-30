import Paper7.CircuitBlocksLocalIndexFiles
import Paper7.CircuitBlocksLocalAssignments

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitLanguages.Relativized CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def gather (N flags book src dst:Term k):Family k:=lineWrite N dst (selectBit N.up flags.up book.up src.up (last k))
theorem gathered (N flags book src dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (n:ℕ) (x:Fin (CompactRank.count f n)→Bool)
    (dim:N.eval v=n) (fspace:flags.eval v+n≤dst.eval v) (rspace:book.eval v+(n+1)*(n+1)≤dst.eval v) (sspace:src.eval v+n≤dst.eval v)
    (line_:Line m (flags.eval v) n f) (rank_:RankBoard m (book.eval v) n f) (bits:∀i:Fin (CompactRank.count f n),m (src.eval v+i.val:ℕ)=x i):
    let out:=rows 0 m ((gather N flags book src dst).rows v)
    (∀i:Fin n,out (dst.eval v+i.val:ℕ)=pick f n x i) ∧ agree (dst.eval v) out m:=by
  let val_:=fun i:ℕ=>if h:i<n then pick f n x ⟨i,h⟩ else false
  have made:=line_result N dst (selectBit N.up flags.up book.up src.up (last k)) v m val_ (by
    intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i;have bound:i<n:=hi.trans_eq dim
    simp only [val_,dif_pos bound]
    exact select_value N.up flags.up book.up src.up (last k) e m (dst.eval v) n f x ⟨i,bound⟩ ((Term.lifted ..).trans dim) (last_value ..)
      (by rwa [Term.lifted]) (by rwa [Term.lifted]) (by rwa [Term.lifted]) (by rwa [Term.lifted]) (by rwa [Term.lifted]) (by simpa only [e,Term.lifted] using bits))
  refine ⟨fun i=>?_,made.2⟩;simpa only [val_,dif_pos i.isLt] using made.1 i.val (dim ▸ i.isLt)

def merge (N px hx dst:Term k):Family k:=lineWrite N dst (binary (· || ·) (lineBit hx.up (last k)) (lineBit px.up (last k)))
theorem merged (N px hx dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (n:ℕ) (H P:Fin n→Bool) (dim:N.eval v=n)
    (hspace:hx.eval v+n≤dst.eval v) (pspace:px.eval v+n≤dst.eval v)
    (hbits:∀i:Fin n,m (hx.eval v+i.val:ℕ)=H i) (pbits:∀i:Fin n,m (px.eval v+i.val:ℕ)=P i):
    let out:=rows 0 m ((merge N px hx dst).rows v)
    (∀i:Fin n,out (dst.eval v+i.val:ℕ)=(H i || P i)) ∧ agree (dst.eval v) out m:=by
  let f:=fun i:ℕ=>if h:i<n then H ⟨i,h⟩ || P ⟨i,h⟩ else false
  have result:=line_result N dst _ v m f (by
    intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i;have bound:i<n:=hi.trans_eq dim
    have read_ (a:Term k) (Y:Fin n→Bool) (fit:a.eval v+n≤dst.eval v) (bits:∀t:Fin n,m (a.eval v+t.val:ℕ)=Y t):
        (lineBit a.up (last k)).Yields e m (dst.eval v) (Y ⟨i,bound⟩):=by
      have addr:(a.up.plus (last k)).eval e=a.eval v+i:=by change a.up.eval e+(last k).eval e=_;rw [Term.lifted,last_value]
      apply bit_yields
      · rw [addr];omega
      · rw [addr];exact bits ⟨i,bound⟩
    simp only [f,dif_pos bound];exact binary_results (· || ·) _ _ (read_ hx H hspace hbits) (read_ px P pspace pbits))
  refine ⟨fun i=>?_,result.2⟩;simpa only [f,dif_pos i.isLt] using result.1 i.val (dim ▸ i.isLt)

structure Seats (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool)
    (m:ℤ→Bool) (ports xs:ℕ):Prop where
  exported:∀s:Signal w g,m (ports+addr s:ℕ)=portBit O p j Y s
  primary:∀i:Fin w,m (xs+i.val:ℕ)=primaryBit O p j Y x i

def placeData (U W h row mask:Term k):Family k:=
  let r:=layout U W h;let hv:=r.top.plus U;let xs:=hv.plus W
  .seq (gather U r.marks r.ports row r.top) (.seq (gather W r.secrets r.masks mask hv) (merge W r.top hv xs))

theorem placed (U W h row mask:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b)
    (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool) (wi:W.eval v=w) (us:U.eval v=w+g)
    (rowRoom:row.eval v+(w+g)≤(layout U W h).top.eval v) (maskRoom:mask.eval v+w≤(layout U W h).top.eval v)
    (ys:∀i:Fin (arity O p j),m (row.eval v+i.val:ℕ)=Y i) (xs:∀i:Fin (hidden O p j),m (mask.eval v+i.val:ℕ)=x i)
    (ar:Indexed O p j m (h.eval v) ((layout U W h).marks.eval v) ((layout U W h).secrets.eval v) ((layout U W h).ports.eval v) ((layout U W h).masks.eval v)):
    let r:=layout U W h;let hv:=r.top.plus U;let ins:=hv.plus W;let out:=rows 0 m ((placeData U W h row mask).rows v)
    Seats O p j Y x out (r.top.eval v) (ins.eval v) ∧ agree (r.top.eval v) out m:=by
  let u:=w+g;let r:=layout U W h;let hv:=r.top.plus U;let ins:=hv.plus W
  let m1:=rows 0 m ((gather U r.marks r.ports row r.top).rows v);let m2:=rows 0 m1 ((gather W r.secrets r.masks mask hv).rows v)
  change mask.eval v+w≤r.top.eval v at maskRoom
  have z:r.secrets.eval v=r.marks.eval v+u:=congrArg (r.marks.eval v+·) us
  have pr:r.ports.eval v=r.secrets.eval v+w:=congrArg (r.secrets.eval v+·) wi
  have hr:r.masks.eval v=r.ports.eval v+(u+1)*(u+1):=by change (endRank r.ports U).eval v=_;rw [rank_end,us]
  have top_:r.top.eval v=r.masks.eval v+(w+1)*(w+1):=by change (endRank r.masks W).eval v=_;rw [rank_end,wi]
  have high:hv.eval v=r.top.eval v+u:=congrArg (r.top.eval v+·) us
  have dst:ins.eval v=hv.eval v+w:=congrArg (hv.eval v+·) wi
  obtain ⟨pv,k1⟩:=gathered U r.marks r.ports row r.top v m (marks O p j) u Y us (by rw [←z,top_,hr,pr];omega)
    (by rw [←hr,top_];omega) rowRoom ar.ports ar.portRank ys
  obtain ⟨sv,k2⟩:=gathered W r.secrets r.masks mask hv v m1 (hiddenBit O p j) w x wi (by rw [←pr,high,top_,hr];omega)
    (by rw [←top_,high];omega) (by rw [high];omega) (ar.privateBits.keep (by rw [←pr,top_,hr];omega) k1)
    (ar.privRank.retain top_.ge k1) (fun i=>(k1 _ (by have bound:=i.isLt;have cap:=Ordinal.bound (hiddenBit O p j) w;change i.val<CompactRank.count _ w at bound;omega)).trans (xs i))
  have before_ (s:Signal w g):m2 (r.top.eval v+addr s:ℕ)=portBit O p j Y s:=
    (k2 _ (by rw [high];have lt:addr s<u:=addr_lt s;omega)).trans (pv (signalOrder s))
  obtain ⟨inputs,k3⟩:=merged W r.top hv ins v m2 w (pick (hiddenBit O p j) w x) (fun i=>portBit O p j Y (.inl i)) wi dst.ge
    (by rw [dst,high];dsimp [u];omega) sv (fun i=>before_ (.inl i))
  simp only [placeData,Family.rows,rows_append]
  change Seats O p j Y x (rows 0 m2 ((merge W r.top hv ins).rows v)) (r.top.eval v) (ins.eval v) ∧ agree (r.top.eval v) _ m
  exact ⟨⟨fun s=>(k3 _ (by rw [dst,high];have lt:addr s<u:=addr_lt s;omega)).trans (before_ s),inputs⟩,
    fun i hi=>(k3 i (by rw [dst,high];omega)).trans ((k2 i (by rw [high];omega)).trans (k1 i hi))⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.placed

