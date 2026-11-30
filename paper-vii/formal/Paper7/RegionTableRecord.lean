import Paper7.RegionTableCursor

namespace Paper7.RegionHierarchy.Tables
open ReductionCalls FiniteThreshold

structure Bank where
  mem:Memory
  elapsed:ℕ

structure Filled {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (P:Code D a S) (m:Memory) (v:Fin n) (limit:ℕ):Prop where
  earlier:∀u:Fin n,u.val<v.val → ∀y,Slot U m u y (P.evaluate u y)
  current:∀y,number y<limit → Slot U m v y (P.evaluate v y)

def record {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n) (x:Interface a v) (s:Bank):Bank:=
  let result:=localRun U W s.mem (P.body v x);let write:=save U s.mem v x result.1
  ⟨write.1,s.elapsed+result.2+write.2+(advance x).steps+1⟩

def recordTime {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n) (x:Interface a v):=
  localPrice U W P (P.body v x)+wordPrice U a W v+(4*a v+1)+1

theorem record_result {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n) (x:Interface a v) (s:Bank)
    (N:n≤U) (ws:∀u,W u≤U) (width:∀u y,(P.evaluate u y).length=W u)
    (old:Filled U P s.mem v (number x)):
    let t:=record U W P v x s;Filled U P t.mem v (number x+1) ∧ t.elapsed=s.elapsed+recordTime U W P v x:=by
  have answer_:∀q:Request D a v,Slot U s.mem q.dst q.bits (P.answer q):=fun q=>old.earlier _ (D.earlier _ _ q.edge) _
  have ran:=local_result U W s.mem P (P.body v x) answer_ width
  rw [←P.formula] at ran
  simp only [record,ran,save_time U W s.mem v x _ (width v x),cursor_cost,recordTime]
  refine ⟨⟨?_,?_⟩,by omega⟩
  · intro u lt y;exact preserve U s.mem v u x y _ _ N (fun eq=>by cases eq;omega) (old.earlier u lt y)
  · intro y lo
    by_cases eq:number y=number x
    · have ident:=number_injective _ eq;subst y;exact saved U s.mem v x _ ((width v x).le.trans (ws v))
    · have prior:=old.current y (by omega)
      exact preserve_at U s.mem v x y _ _ ((width v x).le.trans (ws v)) ((width v y).le.trans (ws v)) (fun h=>eq (congrArg number h.symm)) prior

def region {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n) (x:Interface a v) (s:Bank):Bank:=
  let t:=record U W P v x s;let next:=advance x
  if _e:next.carry=false then region U W P v next.bits t else t
termination_by 2^(a v)-number x
decreasing_by exact cursor_grows x _e

theorem region_result {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n) (x:Interface a v) (s:Bank)
    (N:n≤U) (ws:∀u,W u≤U) (width:∀u y,(P.evaluate u y).length=W u)
    (work:ℕ) (price_:∀y,recordTime U W P v y≤work) (old:Filled U P s.mem v (number x)):
    let t:=region U W P v x s;Filled U P t.mem v (2^a v) ∧ t.elapsed≤s.elapsed+(2^a v-number x)*work:=by
  generalize eq:2^a v-number x=j
  induction j using Nat.strong_induction_on generalizing s x with
  | h j ih=>
    let mid:=record U W P v x s;let nx:=advance x
    have prev:=record_result U W P v x s N ws width old
    have fee:mid.elapsed≤s.elapsed+work:=prev.2.trans_le (Nat.add_le_add_left (price_ x) _)
    obtain ⟨flag,num⟩:=cursor_digits x
    have range_:=number_lt x
    rw [region]
    by_cases more:nx.carry=false
    · rw [dif_pos more]
      have notEnd:number x+1≠2^a v:=by change (advance x).carry=false at more;rw [flag,decide_eq_false_iff_not] at more;exact more
      have val_:number nx.bits=number x+1:=num.trans (if_neg notEnd)
      have smaller:2^a v-number nx.bits<j:=eq ▸ cursor_grows x more
      obtain ⟨valid,time_⟩:=ih _ smaller nx.bits mid (val_.symm ▸ prev.1) rfl
      refine ⟨valid,?_⟩
      have one:j=(2^a v-number nx.bits)+1:=by omega
      change (region U W P v nx.bits mid).elapsed≤s.elapsed+j*work
      rw [one,Nat.succ_mul];omega
    · rw [dif_neg more]
      have yes:nx.carry=true:=Bool.eq_true_of_not_eq_false more
      have end_:number x+1=2^a v:=by change (advance x).carry=true at yes;rw [flag,decide_eq_true_eq] at yes;exact yes
      have one:j=1:=by omega
      rw [one,Nat.one_mul]
      exact ⟨end_ ▸ prev.1,fee⟩

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.region_result

