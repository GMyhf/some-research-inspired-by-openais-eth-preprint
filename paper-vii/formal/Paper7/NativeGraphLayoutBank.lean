import Paper7.NativeGraphClassMaximum
import Paper7.PermissionBarePacketFields

/-! The same memory holds the source incidence, both ordered symbols
of every edge, and every cumulative rank. Its coordinates can be
lifted through each serializer loop without copying or assuming data. -/
namespace Paper7.NativeGraphTable
open NativePhysicalSlots.Packing NativeGraphCounter NativeGraphLabels NativeGraphProgram NativeGraphTrial NativeGraphMeasure NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree PermissionBareRecordRelation
open NativePhysicalSlots.File

structure Ports (k:ℕ) where
  dims:Dims k
  table:Term k
  classes_:Term k
def Ports.up (P:Ports k):Ports (k+1):=⟨NativeGraphTrial.up P.dims,P.table.up,P.classes_.up⟩
def source:Ports 7:=⟨NativeGraphProgram.dims,final_,groups⟩

structure Ready (P:Ports k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap a:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B):Prop where
  sizes_:(P.dims 0).eval v=E ∧ (P.dims 1).eval v=V ∧ (P.dims 2).eval v=B ∧ (P.dims 3).eval v=W a
  count:P.classes_.eval v=classes a
  edge:pins m cap ((P.dims 4).eval v) V B E (ids x) (ids y)
  labels_:Past m cap ((P.dims 5).eval v) (str (tests E a) (W a)) (off (tests E a) (W a)) (W a) (V+B) (history x y a)
  room:NativeGraphCounter.slot (P.table.eval v) E (classes a)≤cap
  ranks_:Prefix (P.table.eval v) E (classes a) (fun j=>PermissionExposedCompactRank.rank (marks (graphTag x y a) j)) m

theorem Ready.lifted {P:Ports k} {v:Fin k→ℕ} {m:ℤ→Bool} {cap a:ℕ} {x:Fin E→Fin V} {y:Fin E→Fin B}
    (h:Ready P v m cap a x y) (j:ℕ):Ready P.up (extend v j) m cap a x y:=by
  constructor
  · simpa only [Ports.up,NativeGraphTrial.up,Term.lifted] using h.sizes_
  · simpa only [Ports.up,Term.lifted] using h.count
  · simpa only [Ports.up,NativeGraphTrial.up,Term.lifted] using h.edge
  · simpa only [Ports.up,NativeGraphTrial.up,Term.lifted] using h.labels_
  · simpa only [Ports.up,Term.lifted] using h.room
  · simpa only [Ports.up,Term.lifted] using h.ranks_

theorem prepared (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool):
    let v:=widths E V B a;let cap:=end_.eval v;let z:=rows 0 (memory (rawEdges x y Y X)) (whole.rows v)
    Ready source v z cap a x y ∧ Powers z (u.eval v) (u.eval v) cap ∧ agree (u.eval v) z (memory (rawEdges x y Y X)):=by
  let v:=widths E V B a;let H:=final_.eval v;let cap:=end_.eval v;let U:=u.eval v;let input:=memory (rawEdges x y Y X)
  let z:=rows 0 input (whole.rows v);let old:=rows 0 input (program.rows v)
  obtain ⟨power,bytes,pins_,words_⟩:=complete (a:=a) x y Y X
  obtain ⟨keep,grid⟩:=ranks (a:=a) x y Y X
  have card:groups.eval v=classes a:=by rw [groups,Term.times_value];rfl
  have last:cap=NativeGraphCounter.slot H E (classes a):=by change (block final_ (.var 0) groups).eval v=_;rw [at_block,card];rfl
  have le_:H≤cap:=last ▸ Nat.le_add_right ..
  have power':Powers z U U cap:=by
    intro i hi j hj;obtain ⟨fit,yes⟩:=power i hi j hj;exact ⟨fit.trans_le le_,(keep _ fit).trans yes⟩
  have room:U≤H:=by
    have h:PermissionExposedPublicPowers.site U U 0 0<H:=(power 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
    simpa only [PermissionExposedPublicPowers.site,Cuboid.index,Nat.zero_mul,Nat.add_zero] using h.le
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,card,pin_freeze x y old z H cap _ pins_ keep le_,?_,last.ge,grid⟩,power',?_⟩
  · intro i hi w hw;obtain ⟨fit,yes⟩:=words_ i hi w hw;exact ⟨fit.trans_le le_,(keep _ fit).trans yes⟩
  · intro j hj;exact (keep _ (hj.trans_le room)).trans (bytes _ hj)

end Paper7.NativeGraphTable
#print axioms Paper7.NativeGraphTable.prepared
