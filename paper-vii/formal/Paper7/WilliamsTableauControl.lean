import Paper7.WilliamsTableauRowReader

noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy WordSimulation.MultiTape MainUniform MainUniform.Numbers MainUniform.SparseLogic
open NativeDfsControl NativeDfsControl.Files
namespace Fixed
variable {α:Type} {s:α→Word}
theorem bits_ {n:ℕ} (f:α→Fin n→Bool) (r:∀i,Computes s (fun x=>[f x i])):Computes s (fun x=>List.ofFn (f x)):=by
  induction n with
  | zero=>exact (constant s []).computes.congr (fun _=>List.ofFn_zero.symm)
  | succ n ih=>
    apply ((r 0).append (ih (fun x i=>f x i.succ) (fun i=>r i.succ))).congr
    intro x;exact (List.ofFn_succ ..).symm
theorem bool {n:ℕ} (F:(Fin n→Bool)→Bool) (f:α→Fin n→Bool) (r:∀i,Computes s (fun x=>[f x i])):
    Computes s (fun x=>[F (f x)]):=
  (bits_ f r).then_ ((PermissionBridgeOrdinary.finite_file (fun v:Fin n→Bool=>List.ofFn v) (fun v=>[F v])
    List.ofFn_injective).computes.reindex f)
theorem every {n:ℕ} (f:α→Fin n→Prop) (r:∀i,Test s (fun x=>f x i)):Test s (fun x=>∀i,f x i):=by
  induction n with
  | zero=>apply (constant s [true]).computes.congr;intro x;simp [truth]
  | succ n ih=>
    apply replace (and_ (r 0) (ih (fun x i=>f x i.succ) (fun i=>r i.succ)))
    intro x;exact Fin.forall_fin_succ.symm
theorem boolTest {f:α→Bool} (r:Computes s (fun x=>[f x])):Test s (fun x=>f x=true):=by
  apply r.congr;intro x;cases h:f x <;>simp [truth,h]
theorem bitEq {f g:α→Bool} (r:Computes s (fun x=>[f x])) (q:Computes s (fun x=>[g x])):
    Test s (fun x=>f x=g x):=by
  apply replace (iff_ (boolTest r) (boolTest q));intro x;cases f x <;>cases g x <;>simp
theorem fixedTest (v:Prop):Test s (fun _=>v):=(constant s [truth v]).computes
end Fixed
namespace Access
variable {α:Type} {s:α→Word} {I:α→Instance}
theorem static (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val))
    (F:Bool→(Query p.D.q p.D.k 2→Bool)→Bool):
    Computes s (fun x=>[F ((I x).row p (t x)).pick ((I x).row p (t x)).key]):=by
  let code_:=queryCode p.D.q p.D.k 2
  let r:=fun x=>(I x).row p (t x)
  let f:α→Fin (p.D.q+p.D.k*2+1)→Bool:=fun x=>Fin.cons (r x).pick ((r x).key∘code_.symm)
  let op:=fun v:Fin (p.D.q+p.D.k*2+1)→Bool=>F (v 0) (fun i=>v (code_ i).succ)
  have inputs (i):Computes s (fun x=>[f x i]):=by
    refine Fin.cases (pick p src t ts) (fun j=>?_) i
    change Computes _ (fun x=>[(r x).key (code_.symm j)])
    generalize code_.symm j=key_
    rcases key_ with i|⟨i,b⟩;exact reg p src t ts i;exact seen p src t ts i b
  apply (Fixed.bool op f inputs).congr;intro x
  have es:(fun i=>f x (code_ i).succ)=(r x).key:=by funext i;simp [f]
  change [F (r x).pick _]=_;rw [es]
theorem action (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (F:Action p.D.q p.D.k 2→Bool):
    Computes s (fun x=>[F ((I x).row p (t x)).act]):=
  static p src t ts (fun b key_=>F (result (p.select b).machine (code key_)))
theorem stop (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)):
    Test s (fun x=>((I x).row p (t x)).final):=by
  let stop:=fun v:Query p.D.q p.D.k 2→Bool=>truth (p.D.machine.table[code v]=none)
  have a:=static p src t ts (fun _ v=>stop v)
  exact and_ a (Fixed.boolTest (reg p src t ts p.D.accept))
end Access
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.Access.action
#print axioms Paper7.WilliamsTableau.Access.stop
