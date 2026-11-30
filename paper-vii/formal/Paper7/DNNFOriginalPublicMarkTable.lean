import Paper7.DNNFOriginalPublicMarkData

/-! One fixed table prints and executes the complete original liveness
scan. The root's target column is precisely the Boolean mark used for
deterministic projection. Every earlier gate and numeral is preserved. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan

theorem mark_table {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} {e : V≃Fin m}
    (B:GateMemory (p.values v) e D old) (aSmall:addressWidth m<p.bound.eval v):
    let b:=(endGates p).eval v
    let out:=rows 0 old ((fillMark p).rows v)
    agree b out old ∧ ∀t : Fin g,∀h<g+1,out (markAddr b g t.val h)=markValue D t.val h:=by
  let b:=(endGates p).eval v
  let grid:=markGrid p
  let model:=Cuboid.view old b (g+1) 1 (fun i h _=>markValue D i h)
  have before:agree b old model:=Cuboid.view_before old b (g+1) 1 (fun i h _=>markValue D i h)
  have source:=B.transfer aSmall before
  have tm:grid.times.eval v=g:=total_count B
  have ht:grid.levels.eval v=g+1:=stride_value B
  have w:grid.width.eval v=1:=rfl
  have bq:grid.base.eval v=b:=rfl
  have coord (t : Fin g) (h : ℕ) (hh:h<g+1):model (markAddr b g t.val h)=markValue D t.val h:=by
    rw [←index_mark];exact Cuboid.view_cell _ _ _ _ _ _ _ _ hh (by decide)
  have room:grid.base.eval v+grid.times.eval v*(grid.levels.eval v*grid.width.eval v)=(markEnd p).eval v:=by
    rw [bq,tm,ht,w,Nat.mul_one,mark_end B]
  have work:=Cuboid.memory grid (markBody p.up.up.up (Cuboid.tick d) (Cuboid.level d)) v (markEnd p) old model room.le before (by
    intro i hi h hh j hj
    have hu:h<g+1:=hh.trans_eq ht
    have jzero:j=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hj.trans_eq w))
    subst j
    let t:Fin g:=⟨i,hi.trans_eq tm⟩
    let ev:=Cuboid.env v i h 0
    let pp:=p.up.up.up
    have advanced:GateMemory (pp.values ev) e D model:=((source.up i).up h).up 0
    obtain ⟨s1,s2,_⟩:=Cuboid.selections v i h 0
    have lower:(endGates pp).eval ev=b:=by
      change (endGates p.up.up.up).eval (extend (extend (extend v i) h) 0)=_
      rw [end_lift,end_lift,end_lift]
    have bit_:=mark_step advanced (Cuboid.tick d) (Cuboid.level d) t h s1 s2 hu (by
      intro u c hc
      rw [lower];exact coord (down t u) c hc)
    change (markBody pp _ _).Yields ev model (markAddr ((endGates pp).eval ev) g t.val h) _ at bit_
    rw [lower] at bit_
    change _ ∧ _=model (Cuboid.index _ _ _ i h 0)
    rw [ht,w,bq,index_mark,coord t h hu]
    exact bit_)
  rw [tm,ht,w,Nat.mul_one,bq] at work
  refine ⟨fun i hi=>(work _ (hi.trans_le (Nat.le_add_right ..))).trans (before i hi).symm,?_⟩
  intro t h hh
  have low:=Cuboid.inside b g (g+1) 1 t.val h 0 t.isLt hh (by decide)
  rw [index_mark,Nat.mul_one] at low
  exact (work _ low).trans (coord t h hh)

theorem marked_root (D : DAG V g) (t : Fin g):markValue D D.root.val (t.val+1)=(mark D).flags[t.val]:=by
  rw [context_value];simp [mark]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.mark_table
