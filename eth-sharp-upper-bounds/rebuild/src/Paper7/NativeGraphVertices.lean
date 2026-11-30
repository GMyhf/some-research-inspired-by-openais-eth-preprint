import Paper7.NativeGraphVertexRound
import Paper7.NativeGraphIncidenceRows

/-! The full chronological program computes every vertex's label by
feeding its own preceding tape rows back into the candidate scoring
step. The original graph remains accessible after the last vertex. -/
namespace Paper7.NativeGraphTrial
open NativeGraphLabels NativePhysicalSlots.Packing NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree
open PermissionBareRecordRelation
variable {E V B a:ℕ}

theorem pin_freeze (x:Fin E→Fin V) (y:Fin E→Fin B) (m s:ℤ→Bool) (cap cap' base:ℕ)
    (p:pins m cap base V B E (ids x) (ids y)) (old:agree cap s m) (le_:cap≤cap'):
    pins s cap' base V B E (ids x) (ids y):=by
  intro r e he id hi;obtain ⟨safe,bit⟩:=p r e he id hi
  exact ⟨safe.trans_le le_,(old _ safe).trans bit⟩

theorem vertices (q:Dims k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (dims:(q 0).eval v=E ∧ (q 1).eval v=V ∧ (q 2).eval v=B ∧ (q 3).eval v=W a)
    (p:pins m ((q 5).eval v) ((q 4).eval v) V B E (ids x) (ids y)):
    let N:=tests E a;let K:=W a;let H:=(q 5).eval v;let Z:=begin_ H N K (V+B)
    let out:=rows 0 m ((run q).rows v)
    agree H out m ∧ Past out Z H (str N K) (off N K) K (V+B) (history x y a):=by
  let N:=tests E a;let K:=W a;let H:=(q 5).eval v
  let P:=fun j mem=>agree H mem m ∧ Past mem (begin_ H N K j) H (str N K) (off N K) K j (history x y a)
  obtain ⟨ed,vl,vr,ws⟩:=dims
  have len:((q 1).plus (q 2)).eval v=V+B:=by change (q 1).eval v+(q 2).eval v=_;rw [vl,vr]
  have done_:P (((q 1).plus (q 2)).eval v) (rows 0 m ((run q).rows v)):=by
    apply folded _ _ v m P ⟨fun _ _=>rfl,fun j h=>False.elim (Nat.not_lt_zero j h)⟩
    intro j _ s prior
    let z:=extend v j;let t:=begin_ H N K j
    have at_: (beginT (up q) index).eval z=t:=by
      rw [at_begin];simp only [up,z,Term.lifted,index_value,ed,ws];rfl
    have enough:H≤t:=Nat.le_add_right ..
    have next_:begin_ H N K (j+1)=t+off N K+K:=by unfold t begin_ str;rw [Nat.mul_succ];omega
    have real:=selected_vertex (up q) index z s x y (a:=a) (by simpa only [up,z,Term.lifted] using And.intro ed ⟨vl,vr,ws⟩)
    simp only [up,z,Term.lifted,index_value,at_] at real
    obtain ⟨old,new⟩:=real (pin_freeze x y m s H t _ p prior.1 enough) prior.2
    refine ⟨fun i hi=>(old _ (hi.trans_le enough)).trans (prior.1 _ hi),?_⟩
    intro i hi w hw
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|eq
    · obtain ⟨ib,read_⟩:=prior.2 i lt w hw
      exact ⟨ib.trans_le (by rw [next_];omega),(old _ ib).trans read_⟩
    · subst i
      have loc:vertex H (str N K) (off N K) j w=slot t N K+w:=by rfl
      have addr:vertex H (str N K) (off N K) j w=t+off N K+w:=rfl
      exact ⟨by rw [addr,next_];omega,loc ▸ new w hw⟩
  rw [len] at done_;exact done_

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.vertices
