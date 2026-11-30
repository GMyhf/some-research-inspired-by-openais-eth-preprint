import Paper7.QuadraticVerifierPhysicalGateInterpolation
import Paper7.NativeBinaryCopy

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def Source.rows (s : Source w g):List (Poly s.dimension):=SelectedCount.rows s.program s.output s.cut
theorem Source.rows_size (s : Source w g):s.rows.length=SelectedIndex.count s.cut+1:=SelectedCount.row_count ..
theorem Source.rows_at (s : Source w g) (i : Fin (SelectedIndex.count s.cut+1)):
    entry s.rows i.val=s.polynomial i:=by
  have h:i.val<s.rows.length:=i.isLt.trans_eq s.rows_size.symm
  rw [entry,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_ofFn ..

def Source.Cached.stable (s : Source w g) (m p : ℤ→Bool) (top base dst : ℕ) (old : s.Cached m top base)
    (same : agree top p m) (room : top≤dst):s.Cached p dst base:=by
  refine ⟨old.bound.trans room,?_⟩
  intro r i hi j hj
  have inner:=within 0 (s.dimension+1) (s.dimension+1) i j hi hj
  simp only [Nat.zero_add] at inner
  have outer:=within base (SelectedIndex.count s.cut+1) ((s.dimension+1)*(s.dimension+1)) r.val (i*(s.dimension+1)+j) r.isLt inner
  have actual:base+r.val*((s.dimension+1)*(s.dimension+1))+i*(s.dimension+1)+j<top:=by
    apply lt_of_lt_of_le _ old.bound;simpa only [Nat.add_assoc] using outer
  exact (same _ actual).trans (old.at_ r i hi j hj)

def denseRows (R N src dst : Term k):Family k:=writeRect R (widthT N) dst
  (coefficient N.up.up.up src.up.up.up (Cuboid.level k) (Cuboid.column k))
theorem dense_values (R N src dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (rank : R.eval v=SelectedIndex.count s.cut+1) (size : N.eval v=s.dimension) (old : s.Cached m (dst.eval v) (src.eval v)):
    let out:=rows 0 m ((denseRows R N src dst).rows v);let W:=polyCells s.dimension
    ∀r : Fin (SelectedIndex.count s.cut+1),∀j<W,out (dst.eval v+r.val*W+j:ℕ)=Tape.atCell (s.polynomial r) j:=by
  have w_:(widthT N).eval v=polyCells s.dimension:=(width_value N v).trans (congrArg polyCells size)
  let f:=fun (r j : ℕ)=>Tape.atCell (entry s.rows r) j
  have target:=array R (widthT N) dst (coefficient N.up.up.up src.up.up.up (Cuboid.level k) (Cuboid.column k)) v m f (by
    intro mem prior r hr j hj
    let R':Fin (SelectedIndex.count s.cut+1):=⟨r,hr.trans_eq rank⟩
    have pos:dst.eval v≤dst.eval v+r*(widthT N).eval v+j:=by omega
    have h:=old.stable s m mem _ _ _ (fun i hi=>(prior i hi).symm) pos
    have result:=coefficient_value N.up.up.up src.up.up.up (Cuboid.level k) (Cuboid.column k) (Cuboid.env v 0 r j) mem _ s
      (by simpa only [Cuboid.raised] using h) (by simpa only [Cuboid.raised] using size) R' (Cuboid.selections ..).2.1
      (by rw [(Cuboid.selections ..).2.2];exact hj.trans_eq w_)
    change Formula.Yields _ _ _ _ (Tape.atCell (entry s.rows R'.val) j)
    rw [s.rows_at];simpa only [(Cuboid.selections ..).2.2] using result)
  dsimp only;intro r j hj
  simpa only [w_,f,s.rows_at] using target.1 r.val (r.isLt.trans_eq rank.symm) j (hj.trans_eq w_.symm)

theorem paired_views (m p : ℤ→Bool) (a b W : ℕ) (h : view m a W=view p b W) (i : ℕ) (bound : i<W):m (a+i:ℕ)=p (b+i:ℕ):=by
  rw [view_ofFn,view_ofFn,List.ofFn_inj] at h
  exact congrFun h ⟨i,bound⟩

def moveDown (R N a : Term k):Family k:=copyTemplate (R.times (widthT N)) a (.constant 0)
theorem copied_bank (R N a : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (rank : R.eval v=SelectedIndex.count s.cut+1) (size : N.eval v=s.dimension) (space : s.rows.length*polyCells s.dimension≤a.eval v)
    (cells : ∀r : Fin (SelectedIndex.count s.cut+1),∀j<polyCells s.dimension,m (a.eval v+r.val*polyCells s.dimension+j:ℕ)=Tape.atCell (s.polynomial r) j):
    Bank (rows 0 m ((moveDown R N a).rows v)) (s.rows.length*polyCells s.dimension) 0 s.rows:=by
  let len:=s.rows.length*polyCells s.dimension
  have length_:(R.times (widthT N)).eval v=len:=by rw [Term.times_value,width_value,size,rank];unfold len;rw [s.rows_size]
  have copied:=copy_value len (a.eval v) 0 m (Or.inr (by simpa only [Nat.zero_add] using space))
  intro r j hj
  let r':Fin (SelectedIndex.count s.cut+1):=⟨r.val,r.isLt.trans_eq s.rows_size⟩
  have bound:r.val*polyCells s.dimension+j<len:=by simpa only [Nat.zero_add] using within 0 s.rows.length (polyCells s.dimension) r.val j r.isLt hj
  change 0+r.val*polyCells s.dimension+j<_ ∧ _;constructor
  · simpa only [Nat.zero_add] using bound
  · have read_:=paired_views _ _ 0 (a.eval v) len copied (r.val*polyCells s.dimension+j) bound
    have res:=read_.trans (by simpa only [Nat.add_assoc] using cells r' j hj)
    have hr:r'.val<s.rows.length:=r.isLt
    have q:s.rows[r.val]=s.polynomial r':=by simpa only [entry,List.getElem?_eq_getElem hr,Option.getD_some] using s.rows_at r'
    simpa only [moveDown,copy_template,length_,Term.eval,Nat.zero_add,q] using res

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.copied_bank
