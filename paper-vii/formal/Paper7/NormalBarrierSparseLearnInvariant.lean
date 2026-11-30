import Paper7.NormalBarrierSparseLearnTerms

namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support F)
open CircuitEncoding

theorem probe_nonzero {R:Finset (Support w)} (cap:R.card≤t):
    NormalBarrier.test t (binaryValue R) ∅ ∅=true ↔ R.Nonempty:=by
  have eq:=test_correct R (fun _=>(1:F)) t cap (∅:Support w) ∅ (by simp)
  constructor
  · intro yes
    obtain ⟨X,_,_,hit⟩:=eq.mp yes
    by_contra absent
    have empty:=Finset.not_nonempty_iff_eq_empty.mp absent
    simp [empty,moment] at hit
  · intro nonempty
    obtain ⟨D,_,hit⟩:=sparse_radius R (fun _=>(1:F)) t nonempty (fun _ _=>one_ne_zero) cap
    exact eq.mpr ⟨D,Finset.empty_subset _,by simp,hit⟩

theorem probe_win (R:Finset (Support w)) (cap:R.card≤t) (yes:R.Nonempty):
    Winner (binaryValue R) ∅ ∅ (NormalBarrier.greedy t (binaryValue R) (List.finRange w) ∅ ∅):=by
  obtain ⟨X,_,hit⟩:=sparse_radius R (fun _=>(1:F)) t yes (fun _ _=>one_ne_zero) cap
  apply greedy_correct R (fun _=>(1:F)) t cap _ _ _ (List.nodup_finRange w) (by simp) (by simp) (by simp)
  exact ⟨X,Finset.empty_subset _,by simp,hit⟩

def Good (C:Circuit (Fin w)) (t:ℕ) (T:Finset (Support w)) (s:Cursor w):Prop:=
  Bound t s ∧ (∃R,Ledger C t T s R) ∧ Chart t (function C s) s

def Correct (T:Finset (Support w)) (ts:List (Support w)):=ts.Nodup ∧ ts.toFinset=T

theorem success {C:Circuit (Fin w)} {s:Cursor w} (L:Ledger C t T s R) (chart:Chart t (function C s) s)
    (ph:s.phase=.confirm):
    flag ⟨w,C,SparsePhysical.radius w t,s⟩=true ∧ s.O∈R:=by
  have whole:=chart.end_ ph;have part:=full s chart whole
  have winner:=chart.win (by rw [ph];decide)
  have empty:tailIds w s.pos=[]:=List.drop_eq_nil_of_le (by rw [List.length_finRange,whole])
  rw [empty,NormalBarrier.greedy] at winner
  have yes:=confirmation C (SparsePhysical.radius w t) s ph part
  change (flag _=decide (function C s s.Z≠0)) at yes
  rw [decide_eq_true winner.accepts] at yes
  rw [L.source] at winner
  have coeff:=winning_coefficient R (fun _=>(1:F)) s.Z winner
  exact ⟨yes,part ▸ coeff.1⟩

theorem good_step {C:Circuit (Fin w)} {T:Finset (Support w)} (s:Cursor w) (g:Good C t T s):
    match runStep C (SparsePhysical.radius w t) s with|.live u=>Good C t T u|.done_ a=>Correct T a:=by
  obtain ⟨h,⟨R,L⟩,chart⟩:=g
  let a:Case:=⟨w,C,SparsePhysical.radius w t,s⟩
  change (match advance s (flag a) with|.live u=>Good C t T u|.done_ l=>Correct T l)
  have bh:=bounded s (flag a) h
  cases ph:s.phase with
  | probe=>
    obtain ⟨z,o⟩:=clear s chart (h.probe ph)
    have out:=probe_flag C t s ph z o
    change flag a=NormalBarrier.test t (function C s) ∅ ∅ at out;rw [L.source] at out
    by_cases none:s.fuel=0
    · simp only [advance,ph,if_pos none]
      exact finished L (Finset.card_eq_zero.mp (by have q:=L.steps;omega))
    · cases b:flag a with
      | false=>
        simp only [advance,ph,if_neg none,Bool.false_eq_true,if_false]
        apply finished L;apply Finset.not_nonempty_iff_eq_empty.mp;intro yes
        have eq:flag a=true:=out.trans ((probe_nonzero L.cap).mpr yes);rw [b] at eq;contradiction
      | true=>
        simp only [advance,ph,if_neg none,b,if_true] at bh ⊢
        have exists_:R.Nonempty:=(probe_nonzero L.cap).mp (out.symm.trans b)
        have win:=probe_win R L.cap exists_
        rw [←L.source] at win
        exact ⟨bh,⟨R,same_book L rfl rfl⟩,probe_chart s chart (h.probe ph) win⟩
  | pin=>
    let j:Fin w:=⟨s.pos,h.pin ph⟩
    have out:=pin_flag C t s ph j rfl
    simp only [advance,ph] at bh ⊢
    exact ⟨bh,⟨R,same_book L rfl rfl⟩,pin_chart s chart ph j rfl (flag a) out⟩
  | confirm=>
    have answer:=success L chart ph
    have yes:flag a=true:=answer.1
    have book:=erase_book L answer.2
    by_cases stop:s.fuel≤1
    · simp only [advance,ph,yes,if_true,if_pos stop]
      apply finished book;apply Finset.card_eq_zero.mp;have lim:=book.steps
      change (R.erase s.O).card≤s.fuel-1 at lim;omega
    · simp only [advance,ph,yes,if_true,if_neg stop] at bh ⊢
      exact ⟨bh,⟨_,book⟩,initial_chart ..⟩

theorem recovered {C:Circuit (Fin w)} (cap:(sourceTerms C).card≤t) (p:Path C (SparsePhysical.radius w t) (firstCursor w t) l r):
    Correct (sourceTerms C) r:=by
  let k:=SparsePhysical.radius w t;let T:=sourceTerms C
  have follow {s:Cursor w} {ls out} (h:Path C k s ls out) (g:Good C t T s):Correct T out:=by
    induction h with
    | @last_ s out eq=>have a:=good_step s g;change (match runStep C k s with|.live u=>Good C t T u|.done_ v=>Correct T v) at a;rw [eq] at a;exact a
    | @step_ s u ls out eq _ ih=>
      have a:=good_step s g;change (match runStep C k s with|.live v=>Good C t T v|.done_ v=>Correct T v) at a
      rw [eq] at a;exact ih a
  exact follow p ⟨first_bound t w,⟨_,start_book C t cap⟩,initial_chart ..⟩

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.good_step
#print axioms Paper7.NormalBarrier.SparseLearner.recovered

