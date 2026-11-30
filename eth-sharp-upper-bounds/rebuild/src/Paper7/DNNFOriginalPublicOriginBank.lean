import Paper7.DNNFOriginalPublicOriginQuery
import Paper7.WordMultiTapeCuboidReadOnly

/-! The ordinal matrix and the dense compressed-row descriptor bank
are evaluated on the same physical memory. Every source, matrix and
output address belongs to a separate, measured region. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open OrdinarySource WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter

def rowCount (N w : ℕ):=(N+1)*(w+2)
def rowWidth (N w : ℕ):=N+w+1

def tableGrid (b N w : Term d) : Cuboid.Grid d:=⟨Memory.limit b N,(inc N).times (w.plus (.constant 2)),.constant 7,inc (N.plus w)⟩
def body (src b N w : Term d) := pick (Cuboid.level d) (query src.up.up.up b.up.up.up N.up.up.up w.up.up.up (Cuboid.tick d) (Cuboid.column d))
def nextSpace (b N w : Term d) :=
  let p:=tableGrid b N w
  p.base.plus (p.times.times (p.levels.times p.width))
def tableProgram (src b N w : Term d):=(Cuboid.table (tableGrid b N w) (body src b N w)).compile (nextSpace b N w)
def fullProgram (src b N w : Term d):=Family.seq (Memory.program src b N) (tableProgram src b N w)

theorem end_value (b N : Term d) (v : Fin d→ℕ) : (Memory.limit b N).eval v=endOf (b.eval v) (N.eval v):=by
  simp only [Memory.limit,Term.plus,Term.eval,Bin.eval,Term.times_value,Memory.inc,Memory.levels,Memory.width,endOf]

theorem upgraded (file : Input xs old src b (endOf b xs.length)) (mem : ℤ→Bool) (D : ℕ)
    (prior : agree (endOf b xs.length) old mem) (room : endOf b xs.length≤D) : Input xs mem src b D:=by
  refine ⟨file.positive,file.before,room,?_,?_⟩
  · intro i hi
    have below:src+i<b:=by have:=file.before;omega
    exact (prior _ (below.trans_le (Nat.le_add_right ..))).symm.trans (file.events i hi)
  · intro t ht h hh j hj
    have below:=Cuboid.inside b (xs.length+1) (xs.length+2) (xs.length+1) t h j (Nat.lt_succ_of_le ht) hh hj
    exact (prior _ below).symm.trans (file.stack t ht h hh j hj)

theorem stacked (src b N : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (xs : List Bool) (positive : 0<xs.length)
    (len : N.eval v=xs.length) (before : src.eval v+N.eval v≤b.eval v)
    (bits : ∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=source xs i) :
    Input xs (rows 0 old ((Memory.program src b N).rows v)) (src.eval v) (b.eval v) (endOf (b.eval v) xs.length):=by
  refine ⟨positive,len ▸ before,le_rfl,?_,?_⟩
  · intro i hi
    have index_:i<N.eval v:=len ▸ hi
    have low:src.eval v+i<b.eval v:=by omega
    have budget:b.eval v≤(Memory.limit b N).eval v:=by rw [end_value];exact Nat.le_add_right ..
    have touched:=Memory.stored src b N v old (source xs) before bits _ (low.trans_le budget)
    have prior:=Cuboid.view_before old (b.eval v) (N.eval v+2) (N.eval v+1) (fun u k l=>lane (history (source xs) u) k l) _ low
    exact touched.trans (prior.symm.trans (bits i index_))
  · intro t ht h hh j hj
    rw [←len] at ht hh hj ⊢
    exact Memory.at_cell src b N v old (source xs) before bits t h j ht hh hj

def address (b N w i h j : ℕ):=Cuboid.index (endOf b N) 7 (rowWidth N w) i h j

theorem full_data (src b N w : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (s : Shape V)
    (len:N.eval v=(postorder s).length) (before:src.eval v+N.eval v≤b.eval v)
    (input_:∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=source (postorder s) i) :
    let xs:=postorder s
    let work:=rows 0 old ((fullProgram src b N w).rows v)
    agree (b.eval v) work old ∧ ∀i<rowCount xs.length (w.eval v),∀h<7,∀j<rowWidth xs.length (w.eval v),
      work (address (b.eval v) xs.length (w.eval v) i h j)=read (channel h) j ((generate (w.eval v) xs)[i]?):=by
  let xs:=postorder s
  let p:=tableGrid b N w
  let state:=rows 0 old ((Memory.program src b N).rows v)
  have pos : 0<xs.length:=by cases s <;> simp [xs,postorder]
  have pres:=stacked src b N v old xs pos len before input_
  have geom : p.base.eval v=endOf (b.eval v) xs.length ∧ p.times.eval v=rowCount xs.length (w.eval v) ∧
      p.levels.eval v=7 ∧ p.width.eval v=rowWidth xs.length (w.eval v):=by
    simp only [p,tableGrid,end_value,Term.times_value,inc,Term.plus,Term.eval,Bin.eval,len,rowCount,rowWidth,xs,and_self]
  have fits:Cuboid.stop p v≤(nextSpace b N w).eval v:=by
    simp only [nextSpace,Cuboid.stop,p,Term.plus,Term.eval,Bin.eval,Term.times_value,le_refl]
  let values:ℕ→ℕ→ℕ→Bool:=fun i h j=>read (channel h) j ((generate (w.eval v) xs)[i]?)
  have init_:=Cuboid.independent p (body src b N w) v (nextSpace b N w) state values fits (by
    intro m prior i _ h _ j _
    let env:=Cuboid.env v i h j
    let dst:=Cuboid.index (p.base.eval v) (p.levels.eval v) (p.width.eval v) i h j
    have grown:Input xs m (src.eval v) (b.eval v) dst:=by
      apply upgraded pres m dst
      · rw [geom.1] at prior;exact prior
      · unfold dst Cuboid.index;rw [geom.1];omega
    obtain ⟨it,hv,jv⟩:=Cuboid.selections v i h j
    have result_:=picked_channel (Cuboid.level d) (query src.up.up.up b.up.up.up N.up.up.up w.up.up.up (Cuboid.tick d) (Cuboid.column d)) env m dst (fun pin=>read pin j ((generate (w.eval v) xs)[i]?)) (by
      intro pin
      have bit:=query_result src.up.up.up b.up.up.up N.up.up.up w.up.up.up (Cuboid.tick d) (Cuboid.column d) pin env m s dst
        (by simpa only [env,Cuboid.raised] using grown) (by simpa only [env,Cuboid.raised] using len)
      let valueAt (u t k : ℕ):=read pin k ((generate u xs)[t]?)
      have aligned:valueAt (w.up.up.up.eval env) ((Cuboid.tick d).eval env) ((Cuboid.column d).eval env)=valueAt (w.eval v) i j:=by
        dsimp only [env];rw [Cuboid.raised,it,jv]
      exact ⟨bit.1,bit.2.trans aligned⟩)
    change (Cuboid.level d).eval env=h at hv
    rw [hv] at result_;exact result_)
  dsimp only
  constructor
  · intro i hi
    change rows 0 old (((Memory.program src b N).rows v)++((tableProgram src b N w).rows v)) i=_
    rw [Flat.rows_append]
    have below:b.eval v≤p.base.eval v:=by rw [geom.1];exact Nat.le_add_right .. 
    have untouched:=Memory.stored src b N v old (source xs) before input_ i (by
      rw [end_value];exact hi.trans_le (Nat.le_add_right ..))
    exact (init_.2 i (hi.trans_le below)).trans (untouched.trans (Cuboid.view_before old (b.eval v) (N.eval v+2) (N.eval v+1) _ i hi).symm)
  intro i hi h hh j hj
  change rows 0 old (((Memory.program src b N).rows v)++((tableProgram src b N w).rows v)) _=_
  rw [Flat.rows_append]
  have result_:=init_.1 i (geom.2.1 ▸ hi) h (geom.2.2.1 ▸ hh) j (geom.2.2.2 ▸ hj)
  simpa only [geom.1,geom.2.2.1,geom.2.2.2,address] using result_

theorem full (src b N w : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (s : Shape V)
    (len:N.eval v=(postorder s).length) (before:src.eval v+N.eval v≤b.eval v)
    (input_:∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=source (postorder s) i) :
    let xs:=postorder s
    let work:=rows 0 old ((fullProgram src b N w).rows v)
    ∀i<rowCount xs.length (w.eval v),∀h<7,∀j<rowWidth xs.length (w.eval v),
      work (address (b.eval v) xs.length (w.eval v) i h j)=read (channel h) j ((generate (w.eval v) xs)[i]?):=
  (full_data src b N w v old s len before input_).2

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand.full
