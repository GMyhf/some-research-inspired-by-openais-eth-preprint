import Paper7.NativeGraphClassFlags
import Paper7.NativeGraphPrefixSweep
import Paper7.NativeGraphVertexProgram
import Paper7.NativePhysicalSlotRanks

/-! One actual table yields every ordered class load and the
chronological rank of each original edge, without a supplied maximum,
rank, assignment or filled packet. -/
namespace Paper7.NativeGraphProgram
open NativeGraphLabels NativeGraphTrial NativePhysicalSlots.Packing NativeGraphCounter NativeGraphMeasure
open NativePhysicalSlots NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree Public
open PermissionBareRecordRelation

def groups:Term 7:=(Term.var 6).times (.var 6)
def inGroup:Rel 9:=namedClass (up (up dims)) index index.up
def allClasses:Family 7:=sweep groups (.var 0) final_ final_ inGroup
def whole:Family 7:=.seq program allClasses
def end_:Term 7:=block final_ (.var 0) groups

def marks (tag:Fin E→Class a) (c:ℕ):ℕ→Bool:=fun t=>
  if h:c<classes a then extendFlags (classMask tag ((number a).symm ⟨c,h⟩)) t else false

theorem on_class (tag:Fin E→Class a) (c:Class a) (t:ℕ):
    marks tag (number a c).val t=extendFlags (classMask tag c) t:=by
  rw [marks,dif_pos (number a c).isLt];change extendFlags (classMask tag ((number a).symm ((number a) c))) t=_;rw [Equiv.symm_apply_apply]

theorem at_flag (q:Dims k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (qs:(q 0).eval v=E ∧ (q 1).eval v=V ∧ (q 2).eval v=B ∧ (q 3).eval v=W a)
    (p:pins m C ((q 4).eval v) V B E (ids x) (ids y))
    (old:Past m C ((q 5).eval v) (str (tests E a) (W a)) (off (tests E a) (W a)) (W a) (V+B) (history x y a))
    (c:Fin (classes a)) (i:Fin E):
    observes (namedClass (up (up q)) index index.up) v m C c.val i.val=marks (graphTag x y a) c.val i.val:=by
  let z:=extend (extend v c.val) i.val
  have chk:=class_ (up (up q)) index index.up z m C x y (a:=a)
  simp only [up,z,index_value,Term.lifted] at chk
  have valid:=chk qs p old i rfl
  have same:(c.val=(number a (graphTag x y a i)).val)↔graphTag x y a i=(number a).symm c:=by
    constructor
    · intro eq;apply (number a).injective;rw [Equiv.apply_symm_apply];exact Fin.ext eq.symm
    · intro eq;rw [eq,Equiv.apply_symm_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [observes,decide_eq_true_eq,marks,dif_pos c.isLt,extendFlags,dif_pos i.isLt,classMask,decide_eq_true_eq]
  exact valid.trans same

theorem ranks (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool):
    let v:=widths E V B a;let m:=memory (rawEdges x y Y X);let tag:=graphTag x y a;let out:=rows 0 m (whole.rows v)
    agree (final_.eval v) out (rows 0 m (program.rows v)) ∧
      Prefix (final_.eval v) E (classes a) (fun c=>PermissionExposedCompactRank.rank (marks tag c)) out:=by
  let v:=widths E V B a;let m:=memory (rawEdges x y Y X);let s:=rows 0 m (program.rows v);let C:=final_.eval v;let tag:=graphTag x y a
  obtain ⟨_,_,p,old⟩:=complete (a:=a) x y Y X
  have size:groups.eval v=classes a:=by rw [groups,Term.times_value];rfl
  have E_:(Term.var (k:=7) 0).eval v=E:=rfl
  obtain ⟨keep,grid⟩:=all_prefix groups (.var 0) final_ final_ inGroup v s le_rfl
  rw [E_,size] at grid
  simp only [whole,Family.rows,rows_append];refine ⟨keep,?_⟩
  intro c hc row hr j hj
  let cc:Fin (classes a):=⟨c,hc⟩
  have fees:PermissionExposedCompactRank.rank (observes inGroup v s C c) row=PermissionExposedCompactRank.rank (marks tag c) row:=by
    apply NativeGraphTrial.rank_congr;intro t ht
    let i:Fin E:=⟨t,ht.trans_le hr⟩
    have qs:(dims 0).eval v=E ∧ (dims 1).eval v=V ∧ (dims 2).eval v=B ∧ (dims 3).eval v=W a:=⟨rfl,rfl,rfl,rfl⟩
    exact at_flag dims v s C x y qs p old cc i
  exact (grid c hc row hr j hj).trans (congrArg (fun z=>decide (j=z)) fees)

theorem original_marks (tag:Fin E→Class a) (c:Class a):
    PermissionExposedCompactRank.rank (marks tag (number a c).val) E=load tag c:=by
  rw [show marks tag (number a c).val=extendFlags (classMask tag c) from funext (on_class tag c)]
  exact rank_counted ..

theorem original_rank (tag:Fin E→Class a) (i:Fin E):
    PermissionExposedCompactRank.rank (marks tag (number a (tag i)).val) i.val=(Packing.rank tag i).val:=by
  rw [show marks tag (number a (tag i)).val=extendFlags (classMask tag (tag i)) from funext (on_class tag (tag i))]
  have v:=rank_ordinal (classMask tag (tag i)) (Packing.rank tag i)
  rw [rank_at] at v;exact v

end Paper7.NativeGraphProgram
#print axioms Paper7.NativeGraphProgram.ranks
