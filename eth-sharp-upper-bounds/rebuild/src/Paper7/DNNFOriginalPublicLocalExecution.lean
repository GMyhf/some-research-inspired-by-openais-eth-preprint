import Paper7.DNNFOriginalPublicLocalGrid

/-! The actual sequential row stream implements every distinct
bag-by-assignment update and keeps all original bytes and mask digits. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter

def streamOf (p : Params d) (f : Formula (d+2)) (v : Fin d→ℕ):=((grid p f).compile p.scratch).rows v

theorem grid_execution (p : Params d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : Formula (d+2))
    (ind : ∀k < p.bags.eval v,∀r < p.masks.eval v,LocalAt (cell p f v k r) (p.tables.eval v))
    (safe : ∀k < p.bags.eval v,∀r < p.masks.eval v,f.safe (pair v k r) (p.scratch.eval v)) :
    (∀k < p.bags.eval v,∀r < p.masks.eval v,
      rows 0 old (streamOf p f v) (p.tables.eval v+k*p.masks.eval v+r:ℕ)=f.value (pair v k r) old) ∧
      agree (p.tables.eval v) (rows 0 old (streamOf p f v)) old:=by
  let c:=grid p f
  have distint : ((c.tasks v).map Assignment.dst).Nodup:=by change (((grid p f).tasks v).map Assignment.dst).Nodup;rw [destinations];exact List.nodup_range'
  have located (a : Assignment) (ha : a∈c.tasks v) :=(coords p f v a).mp ha
  have prep (a : Assignment) (ha : a∈c.tasks v) : p.tables.eval v ≤ a.dst ∧ LocalAt a (p.tables.eval v) ∧ a.valid (p.scratch.eval v):=by
    obtain ⟨k,hk,r,hr,rfl⟩:=located a ha
    have place:=cell_address p f v k r hk hr
    exact ⟨place.1,ind k hk r hr,place.2,safe k hk r hr⟩
  have real:=assignment_batch c v p.scratch old (p.tables.eval v) distint (fun a h=>(prep a h).1)
    (fun a h=>(prep a h).2.1) (fun a h=>(prep a h).2.2)
  constructor
  · intro k hk r hr
    exact real.1 _ ((coords p f v _).mpr ⟨k,hk,r,hr,rfl⟩)
  · intro i hi
    have room : p.tables.eval v ≤ p.scratch.eval v:=Nat.le_add_right ..
    exact real.2 i (hi.trans_le room) (fun a ha=>Nat.ne_of_lt (hi.trans_le (prep a ha).1))

def initialRows (p : Params d) (v : Fin d→ℕ):=streamOf p (.fixed true) v

theorem initial_values (p : Params d) (v : Fin d→ℕ) (old : ℤ→Bool) :
    (∀k < p.bags.eval v,∀r < p.masks.eval v,
      rows 0 old (initialRows p v) (p.tables.eval v+k*p.masks.eval v+r:ℕ)=true) ∧
      agree (p.tables.eval v) (rows 0 old (initialRows p v)) old:=by
  exact grid_execution p v old (.fixed true) (by intros;intro _ _ _ _;rfl) (by intros;trivial)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.initial_values
