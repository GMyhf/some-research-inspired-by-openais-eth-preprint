import Paper7.DNNFOriginalPublicRawFilter

/-! Exact and bounded executions for each raw dispatch, with the payload
counter and parser mode changed only by unit head instructions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def setupWork (t : Action) (a : ℕ):=t.next.index+1+(match t.skip with | .none=>1 | .name=>7*a+2 | .literal=>7*a+2+1)

theorem loaded (t : Action) (a : ℕ) (out : List Z) :
    Does (setup t) (small 0 0 a out) (setupWork t a) (small t.next.index (t.skip.amount a) a out):=by
  let S:=small 0 0 a out
  let B:=small t.next.index 0 a out
  have first_ : Does (advance 0 t.next.index) S (t.next.index+1) B:=by
    have h:=advanced S 0 t.next.index
    change Does _ _ _ (S.set 0 (0+t.next.index)) at h
    simpa only [S,set_mode',Nat.zero_add] using h
  have copied_ : Does (copyAdd 2 1 3) B (7*a+2) (small t.next.index a a out):=by
    have h:=copied B 2 1 3 (by decide) (by decide) (by decide) rfl
    change Does _ _ _ (B.set 1 (0+a)) at h
    simpa only [B,set_skip',Nat.zero_add] using h
  cases st:t.skip with
  | none=>simpa only [setup,setupWork,st,Skip.amount] using Does.seq first_ (Does.skip B)
  | name=>simpa only [setup,setupWork,st,Skip.amount] using Does.seq first_ copied_
  | literal=>
    let C:=small t.next.index a a out
    have inc_ : Does (.inc 1) C 1 (C.set 1 (a+1)):=Does.inc ..
    rw [show C.set 1 (a+1)=small t.next.index (a+1) a out from by simp only [C,set_skip']] at inc_
    simpa only [setup,setupWork,st,Skip.amount] using Does.seq first_ (Does.seq copied_ inc_)

theorem handled (g : Scan.Item→Stmt Z k) (t : Action) (a : ℕ) {s v : Store Z k} {n : ℕ} (ran : Emission g t.emit s n v) :
    Does (body g t) (pack (params 0 0 a) s) (setupWork t a+n) (running t.next (t.skip.amount a) a v):=by
  have change_:=preserve_child s.reg (loaded t a s.out)
  cases e:t.emit with
  | none=>
    rw [e] at ran;obtain ⟨rfl,rfl⟩:=ran
    exact Does.seq change_ (by simp only [e];exact Does.skip _)
  | some x=>
    rw [e] at ran
    apply Does.seq change_
    simp only [e]
    exact local_run _ ran

theorem classified (g : Scan.Item→Stmt Z k) (m : Mode) (b : Bool) (a : ℕ) {s t : Store Z k} {n : ℕ}
    (ran : Emission g (transition m b).emit s n t) :
    let r:=transition m b
    ∃h,h≤n+7*a+25 ∧ Does (program g (.bit b)) (running m 0 a s) h (running r.next (r.skip.amount a) a t) := by
  let r:=transition m b
  let S:=running m 0 a s
  let ops:=modes.map (fun m=>body g (transition m b))
  have current : ops[m.index]?=some (body g r):=by simp [ops,List.getElem?_map,Mode.in_order,r]
  have at_ : S.reg (parent k (0:Fin 4))=m.index:=at_parent .. 
  have cleaned : S.set (parent k (0:Fin 4)) 0=pack (params 0 0 a) s:=by simp [S,running,set_parent,set_mode]
  have dispatch:=selected ops (parent k (0:Fin 4)) S _ m.index (setupWork r a+n) (body g r) current at_ (by rw [cleaned];exact handled g r a ran)
  have ready : S.reg (parent k (1:Fin 4))=0:=at_parent .. 
  have bound (p : Mode) : p.index≤5:=by cases p <;> decide
  have fee : setupWork r a≤7*a+9:=by
    unfold setupWork;have h:=bound r.next;cases r.skip <;> simp only <;> omega
  have total:=Does.yes (b:=.dec (parent k (1:Fin 4))) ready dispatch
  exact ⟨_,by have h:=bound m;omega,total⟩

theorem skipped (g : Scan.Item→Stmt Z k) (m : Mode) (v : Bool) (j a : ℕ) (s : Store Z k) :
    Does (program g (.bit v)) (running m (j+1) a s) 2 (running m j a s):=by
  let S:=running m (j+1) a s
  let i:=parent k (1:Fin 4)
  have count : S.reg i=j+1:=at_parent .. 
  have step : Does (.dec i) S 1 (S.set i (S.reg i-1)):=Does.dec ..
  rw [count,Nat.add_sub_cancel] at step
  have end_ : S.set i j=running m j a s:=by simp [S,i,running,set_parent,set_skip]
  rw [end_] at step
  exact Does.no (by rw [count];omega) step

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.classified
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.skipped
