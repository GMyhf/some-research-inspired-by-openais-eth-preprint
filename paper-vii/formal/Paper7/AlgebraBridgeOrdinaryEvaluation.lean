import Paper7.AlgebraBridgeOrdinaryFrameBounds
import Paper7.AlgebraBridgeOrdinaryShape

/-! A complete physical-stack evaluation exists for every original
graph. Its instructions depend only on current occupied files. There
are at most 4n-3 actual frame calls, depth at most n, exact accepted
counts, and guaranteed acceptance on the original block-chain promise. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile

def Endpoint.Exact (p:Endpoint) (v:Option ℕ):Prop:=∀k,v=some k→k=p.count

theorem evaluated (p:Endpoint):∃v:Option ℕ,
    ∃ev:Evaluation (Allowed p.total) (fresh p) (reply (width p.total) v),
      ev.calls+3≤4*p.query.graph.n ∧ ev.depth≤p.query.graph.n ∧
      p.Exact v ∧ (p.Structured→v.isSome=true):=by
  have main (n:ℕ):∀p:Endpoint,p.query.graph.n=n→∀N:ℕ,p.total=N→∃v:Option ℕ,
      ∃ev:Evaluation (Allowed N) (fresh p) (reply (width N) v),
        ev.calls+3≤4*p.query.graph.n ∧ ev.depth≤p.query.graph.n ∧
        p.Exact v ∧ (p.Structured→v.isSome=true):=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro p size N global
      cases h:p.inspect with
      | finish v=>
        have go:Allowed N (fresh p) (.complete (reply (width N) v)):=by
          simpa only [Frame.raw,Frame.event,Frame.total,h,actionEvent,global] using
            frame_allowed (.inl p:Frame)
        let ev:Evaluation (Allowed N) (fresh p) (reply (width N) v):=.returned go
        refine ⟨v,ev,?_,?_,?_,?_⟩
        · have pos:=p.positive
          change 1+3≤4*p.query.graph.n
          omega
        · exact Nat.zero_le _
        · intro k hk
          rw [hk] at h
          exact p.finish_sound k h
        · intro law
          cases v with
          | none=>exact False.elim (p.unknown_unstructured h law)
          | some k=>rfl
      | fork l r=>
        obtain ⟨gl,gr,total,smL,smR,product⟩:=p.fork_contract l r h
        obtain ⟨x,el,cl,dl,sl,tl⟩:=ih l.query.graph.n (by omega) l rfl N (gl.trans global)
        obtain ⟨y,er,cr,dr,sr,tr⟩:=ih r.query.graph.n (by omega) r rfl N (gr.trans global)
        have first_:Allowed N (fresh p) (.descend (fresh l) (fresh r)):=by
          simpa only [Frame.raw,Frame.event,Frame.total,h,actionEvent,global] using
            frame_allowed (.inl p:Frame)
        have rightGlobal:r.total=N:=gr.trans global
        have second_:Allowed N (resume (fresh r) (reply (width N) x))
            (.descend (fresh r) (parentProduct N x)):=by
          simpa only [Frame.raw,Frame.event,Frame.total,Returned.raw,Returned.event,
            nextRaw,nextEvent,rightGlobal] using frame_allowed (.inr (.inl (r,x)):Frame)
        have third_:Allowed N (resume (parentProduct N x) (reply (width N) y))
            (.complete (reply (width N) (multiply x y))):=
          frame_allowed (.inr (.inr ⟨N,x,y⟩):Frame)
        let rest:Evaluation (Allowed N) (resume (fresh r) (reply (width N) x))
            (reply (width N) (multiply x y)):=.descended second_ er (.returned third_)
        let ev:Evaluation (Allowed N) (fresh p) (reply (width N) (multiply x y)):=
          .descended first_ el rest
        refine ⟨multiply x y,ev,?_,?_,?_,?_⟩
        · change el.calls+(er.calls+1+1)+1+3≤4*p.query.graph.n
          omega
        · change max (el.depth+1) (max (er.depth+1) 0)≤p.query.graph.n
          exact max_le (by omega) (max_le (by omega) (Nat.zero_le _))
        · intro k hk
          cases x with
          | none=>simp [multiply] at hk
          | some a=>
            cases y with
            | none=>simp [multiply] at hk
            | some b=>
              have eq:a*b=k:=by simpa [multiply] using hk
              exact eq.symm.trans ((congrArg₂ (·*·) (sl a rfl) (sr b rfl)).trans product.symm)
        · intro law
          have children:=p.fork_structured l r h law
          rw [multiply_flag,tl children.1,tr children.2]
          rfl
  exact main p.query.graph.n p rfl p.total rfl

def Endpoint.answer (p:Endpoint):Option ℕ:=Classical.choose (evaluated p)
def Endpoint.evaluation (p:Endpoint):Evaluation (Allowed p.total) (fresh p)
    (reply (width p.total) p.answer):=Classical.choose (Classical.choose_spec (evaluated p))

theorem Endpoint.evaluation_bounds (p:Endpoint):
    p.evaluation.calls+3≤4*p.query.graph.n ∧ p.evaluation.depth≤p.query.graph.n ∧
      p.Exact p.answer ∧ (p.Structured→p.answer.isSome=true):=
  Classical.choose_spec (Classical.choose_spec (evaluated p))

theorem Endpoint.answer_sound (p:Endpoint) (k:ℕ) (yes:p.answer=some k):k=p.count:=
  p.evaluation_bounds.2.2.1 k yes

theorem Endpoint.answer_complete (p:Endpoint) (law:p.Structured):p.answer=some p.count:=by
  have known:=p.evaluation_bounds.2.2.2 law
  cases h:p.answer with
  | none=>rw [h] at known;cases known
  | some k=>rw [p.answer_sound k h]

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.evaluated
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.answer_complete
