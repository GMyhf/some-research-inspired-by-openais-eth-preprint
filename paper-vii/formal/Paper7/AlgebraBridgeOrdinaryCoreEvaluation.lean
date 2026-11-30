import Paper7.AlgebraBridgeOrdinaryCoreBounds
import Paper7.AlgebraBridgeOrdinaryCoreMarks
import Mathlib.Data.Nat.Choose.Basic

/-! The same physical stack produces an exact one-query plan for every
input graph. It makes at most 4n-3 frame calls, and every request vertex
is charged to an actual unknown marked vertex. There is no supplied
decomposition or execution certificate. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open PermissionBridgeQuery (Plan arity answer value merge)

theorem count_le_factorial (p:Endpoint):p.count≤p.query.graph.n.factorial:=by
  simpa only [Endpoint.count,Fintype.card_perm,Fintype.card_fin] using
    Finset.card_le_univ (PermissionBridgeBrute.paths p.query.graph.edge p.query.first p.query.second)

theorem finish_sound (p:Endpoint) (v:Option ℕ) (h:p.inspect=.finish v):
    answer (finish p v) value=p.count:=by
  cases v with
  | none=>simp only [finish,PermissionBridgeQuery.ask,answer,Option.elim_some,Nat.one_mul,query_value]
  | some k=>
    simpa only [finish,PermissionBridgeQuery.known,answer,Option.elim_none,Nat.mul_one] using p.finish_sound k h

theorem finish_factor (p:Endpoint) (v:Option ℕ) (h:p.inspect=.finish v):
    (finish p v).factor≤p.query.graph.n.factorial:=by
  cases v with
  | none=>exact Nat.factorial_pos _
  | some k=>
    change k≤_
    rw [p.finish_sound k h]
    exact count_le_factorial p

theorem evaluated (p:Endpoint):∃q:Plan,
    ∃ev:Evaluation (Allowed p.total) (fresh p) (word p.total q),
      ev.calls+3≤4*p.query.graph.n ∧ ev.depth≤p.query.graph.n ∧
      arity q≤p.query.graph.n ∧ q.factor≤p.query.graph.n.factorial ∧
      answer q value=p.count ∧ Budget p q:=by
  have main (n:ℕ):∀p:Endpoint,p.query.graph.n=n→∀N:ℕ,p.total=N→∃q:Plan,
      ∃ev:Evaluation (Allowed N) (fresh p) (word N q),
        ev.calls+3≤4*p.query.graph.n ∧ ev.depth≤p.query.graph.n ∧
        arity q≤p.query.graph.n ∧ q.factor≤p.query.graph.n.factorial ∧
        answer q value=p.count ∧ Budget p q:=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro p size N global
      cases h:p.inspect with
      | finish v=>
        have go:Allowed N (fresh p) (.complete (word N (finish p v))):=by
          simpa only [Frame.raw,Frame.event,Frame.total,h,stepEvent,global] using
            frame_allowed (.inl p:Frame) trivial
        let ev:Evaluation (Allowed N) (fresh p) (word N (finish p v)):=.returned go
        refine ⟨finish p v,ev,?_,Nat.zero_le _,finish_arity p v,finish_factor p v h,
          finish_sound p v h,finish_budget p v h⟩
        have pos:=p.positive
        change 1+3≤4*p.query.graph.n
        omega
      | fork l r=>
        obtain ⟨gl,gr,total,smL,smR,product⟩:=p.fork_contract l r h
        obtain ⟨x,el,cl,dl,al,fl,sl,bl⟩:=ih l.query.graph.n (by omega) l rfl N (gl.trans global)
        obtain ⟨y,er,cr,dr,ar,fr,sr,br⟩:=ih r.query.graph.n (by omega) r rfl N (gr.trans global)
        have first_:Allowed N (fresh p) (.descend (fresh l) (fresh r)):=by
          simpa only [Frame.raw,Frame.event,Frame.total,h,stepEvent,global] using
            frame_allowed (.inl p:Frame) trivial
        have rightGlobal:r.total=N:=gr.trans global
        have second_:Allowed N (resume (fresh r) (word N x))
            (.descend (fresh r) (parentProduct N x)):=by
          have bound:arity x≤r.total:=by have:=l.bounded;omega
          simpa only [Frame.raw,Frame.event,Frame.total,Returned.raw,Returned.event,
            nextRaw,nextEvent,rightGlobal] using frame_allowed (.inr (.inl (r,x)):Frame) bound
        have joined:arity x+arity y≤N:=by have:=p.bounded;omega
        have third_:Allowed N (resume (parentProduct N x) (word N y))
            (.complete (word N (merge x y))):=
          frame_allowed (.inr (.inr ⟨N,x,y⟩):Frame) joined
        let rest:Evaluation (Allowed N) (resume (fresh r) (word N x))
            (word N (merge x y)):=.descended second_ er (.returned third_)
        let ev:Evaluation (Allowed N) (fresh p) (word N (merge x y)):=
          .descended first_ el rest
        refine ⟨merge x y,ev,?_,?_,?_,?_,?_,fork_budget p l r h x y bl br⟩
        · change el.calls+(er.calls+1+1)+1+3≤4*p.query.graph.n
          omega
        · change max (el.depth+1) (max (er.depth+1) 0)≤p.query.graph.n
          exact max_le (by omega) (max_le (by omega) (Nat.zero_le _))
        · rw [PermissionBridgeQuery.merge_arity]
          omega
        · have bound:=Nat.le_of_dvd (Nat.factorial_pos (l.query.graph.n+r.query.graph.n))
            (Nat.factorial_mul_factorial_dvd_factorial_add l.query.graph.n r.query.graph.n)
          change x.factor*y.factor≤_
          exact (Nat.mul_le_mul fl fr).trans (by simpa only [total] using bound)
        · rw [PermissionBridgeQuery.merge_answer,sl,sr]
          exact product.symm
  exact main p.query.graph.n p rfl p.total rfl

def plan (p:Endpoint):Plan:=Classical.choose (evaluated p)
def evaluation (p:Endpoint):Evaluation (Allowed p.total) (fresh p) (word p.total (plan p)):=
  Classical.choose (Classical.choose_spec (evaluated p))

theorem evaluation_bounds (p:Endpoint):
    (evaluation p).calls+3≤4*p.query.graph.n ∧ (evaluation p).depth≤p.query.graph.n ∧
      arity (plan p)≤p.query.graph.n ∧ (plan p).factor≤p.query.graph.n.factorial ∧
      answer (plan p) value=p.count ∧ Budget p (plan p):=
  Classical.choose_spec (Classical.choose_spec (evaluated p))

theorem plan_arity (p:Endpoint):arity (plan p)≤p.query.graph.n:=(evaluation_bounds p).2.2.1
theorem plan_factor (p:Endpoint):(plan p).factor≤p.query.graph.n.factorial:=(evaluation_bounds p).2.2.2.1
theorem plan_exact (p:Endpoint):answer (plan p) value=p.count:=(evaluation_bounds p).2.2.2.2.1
theorem plan_budget (p:Endpoint):Budget p (plan p):=(evaluation_bounds p).2.2.2.2.2

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.evaluated
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.plan_exact
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.plan_budget
