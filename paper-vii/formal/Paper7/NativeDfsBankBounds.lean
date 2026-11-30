import Paper7.NativeDfsBankAction

namespace Paper7.NativeDfsBudget.Bank

theorem preserved {q:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss):
    Fits q ws (stackStep ws ss):=by
  obtain ⟨wl,wv,sl,sv⟩:=ok
  refine ⟨wl,wv,?_⟩
  cases ss with
  | nil=>simp [stackStep]
  | cons s ss=>
    have ⟨bp,dm,cu⟩:=sv s (by simp)
    have rest:∀x∈ss,Small q x:=fun x h=>sv x (by simp [h])
    simp only [List.length_cons] at sl
    have pop_:ss.length≤ws.length+1 ∧ ∀x∈ss,Small q x:=⟨by omega,rest⟩
    cases eq_:ws.drop ss.length with
    | nil=>simpa only [stackStep,eq_] using pop_
    | cons w tail=>
      have more:ss.length<ws.length:=by
        have H:=congrArg List.length eq_;simp only [List.length_drop,List.length_cons] at H;omega
      by_cases live:s.cursor≤s.degree
      · have parent:Small q {s with cursor:=s.cursor+1}:=⟨bp,dm,by dsimp;omega⟩
        by_cases fit:w*s.cursor≤s.budget
        · have child:Small q ⟨s.budget-w*s.cursor,s.degree-s.cursor,0⟩:=⟨by dsimp;omega,by dsimp;omega,by dsimp;omega⟩
          simp only [stackStep,eq_,if_pos live,if_pos fit,List.length_cons,List.forall_mem_cons]
          exact ⟨by omega,child,parent,rest⟩
        · simp only [stackStep,eq_,if_pos live,if_neg fit,List.length_cons,List.forall_mem_cons]
          exact ⟨sl,parent,rest⟩
      · simpa only [stackStep,eq_,if_neg live] using pop_

theorem root_fit (q p m:ℕ) (ws:List ℕ) (wl:ws.length+1<q) (wv:∀w∈ws,w<q) (bp:p<q) (dm:m+1<q):
    Fits q ws (pushRoot p m):=by
  refine ⟨wl,wv,by simp [pushRoot],?_⟩
  intro x hx;simp only [pushRoot,List.mem_singleton] at hx
  subst x;exact ⟨bp,dm,by dsimp;omega⟩

theorem iter_fits {q:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) (j:ℕ):
    Fits q ws ((stackStep ws)^[j] ss):=by
  induction j with
  | zero=>exact ok
  | succ n ih=>rw [Function.iterate_succ_apply'];exact preserved ih

theorem iter_run (ws:List ℕ) (j:ℕ) (ss:List Slot):compactRun ws j ss=(stackStep ws)^[j] ss:=by
  induction j generalizing ss with
  | zero=>rfl
  | succ n ih=>simp only [compactRun,Function.iterate_succ_apply,ih]

theorem ends (ws:List ℕ) (p m:ℕ):
    (stackStep ws)^[traffic ws p m] (pushRoot p m)=[]:=by
  have h:expand ws ((stackStep ws)^[traffic ws p m] (pushRoot p m))=[]:=by
    rw [←iter_run,run_slots,root_expanded]
    exact (walk ws p m [] []).1
  cases e:(stackStep ws)^[traffic ws p m] (pushRoot p m) with
  | nil=>rfl
  | cons s ss=>rw [e,expand] at h;contradiction

theorem first_stop (ws:List ℕ) (p m:ℕ):∃j,j+1≤traffic ws p m ∧
    (∀i≤j,(stackStep ws)^[i] (pushRoot p m)≠[]) ∧ (stackStep ws)^[j+1] (pushRoot p m)=[]:=by
  have ex:∃t,(stackStep ws)^[t] (pushRoot p m)=[]:=⟨_,ends ws p m⟩
  let t:=Nat.find ex
  have hit:(stackStep ws)^[t] (pushRoot p m)=[]:=Nat.find_spec ex
  have low:t≤traffic ws p m:=Nat.find_min' ex (ends ws p m)
  have nz:t≠0:=by intro e;rw [e] at hit;contradiction
  refine ⟨t-1,by omega,?_,?_⟩
  · intro i hi;exact Nat.find_min ex (show i<t by omega)
  · rwa [Nat.sub_add_cancel (by omega:1≤t)]

end Paper7.NativeDfsBudget.Bank
#print axioms Paper7.NativeDfsBudget.Bank.first_stop
