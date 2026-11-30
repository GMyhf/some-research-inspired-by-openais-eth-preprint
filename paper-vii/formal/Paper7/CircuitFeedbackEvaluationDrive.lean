import Paper7.CircuitFeedbackEvaluationAdvance

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Plan
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

theorem carry (i d:ℕ) (pos:0<d):
    let a:=i/d;let r:=i%d;let done_:=r+1=d
    (i+1)/d=(if done_ then a+1 else a) ∧ (i+1)%d=(if done_ then 0 else r+1):=by
  let a:=i/d;let r:=i%d;have shape:d*a+r=i:=Nat.div_add_mod i d;have small:r<d:=Nat.mod_lt i pos
  change (i+1)/d=(if r+1=d then a+1 else a) ∧ (i+1)%d=(if r+1=d then 0 else r+1)
  by_cases end_:r+1=d
  · have eq:i+1=d*(a+1)+0:=by rw [Nat.mul_add,Nat.mul_one,Nat.add_zero];omega
    rw [eq,Nat.mul_add_div pos,Nat.mul_add_mod];simp [end_]
  · have lt:r+1<d:=by omega
    have eq:i+1=d*a+(r+1):=by omega
    rw [eq,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt];simp [end_]

theorem steps (s:Plan k) (L sum_ oldRows:Term k) (v:Fin k → ℕ) (m:ℤ → Bool) (rs:List Row) (p:Graph w g) (X:Cut w g) (o:Fin g)
    (marker:(ℤ → Bool) → Prop) (initial:marker m) (state_:State s L sum_ oldRows v m p X o 0 0)
    (next:∀(z:ℤ → Bool) (a r:ℕ),marker z → State s L sum_ oldRows v z p X o a r → a<2^s.K.eval v → r<2^s.H.eval v → 
      let out:=rows 0 z rs;let done_:=r+1=2^s.H.eval v
      out 0=decide (done_ ∧ a+1=2^s.K.eval v) ∧ State s L sum_ oldRows v out p X o (if done_ then a+1 else a) (if done_ then 0 else r+1) ∧ marker out):
    let old:=Walsh.Replay.iterateRows rs m;let h:=2^s.H.eval v;let K:=2^s.K.eval v
    (∀i≤h*K,State s L sum_ oldRows v (old i) p X o (i/h) (i%h) ∧ marker (old i)) ∧
    (∀i<h*K,old (i+1) 0=decide (i+1=h*K)):=by
  let old:=Walsh.Replay.iterateRows rs m;let h:=2^s.H.eval v;let K:=2^s.K.eval v;have pos:0<h:=Nat.two_pow_pos _
  have iter (i:ℕ) (hi:i<h*K) (stored:State s L sum_ oldRows v (old i) p X o (i/h) (i%h) ∧ marker (old i)):
      old (i+1) 0=decide (i+1=h*K) ∧ State s L sum_ oldRows v (old (i+1)) p X o ((i+1)/h) ((i+1)%h) ∧ marker (old (i+1)):=by
    have a:i/h<K:=(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm]);have r:=Nat.mod_lt i pos
    obtain ⟨bit,st,pin⟩:=next (old i) (i/h) (i%h) stored.2 stored.1 a r
    have flag:=terminal (s.K.eval v) (s.H.eval v) (i/h) (i%h) a r
    change (h*(i/h)+i%h+1=2^(s.H.eval v+s.K.eval v))↔i%h+1=h ∧ i/h+1=K at flag
    rw [Nat.div_add_mod,pow_add] at flag
    have eq:decide (i%h+1=h ∧ i/h+1=K)=decide (i+1=h*K):=by apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact flag.symm
    obtain ⟨c,d⟩:=carry i h pos
    exact ⟨bit.trans eq,by rw [c,d];exact st,pin⟩
  have all_ (i:ℕ) (hi:i≤h*K):State s L sum_ oldRows v (old i) p X o (i/h) (i%h) ∧ marker (old i):=by
    induction i with
    | zero=>simp only [Nat.zero_div,Nat.zero_mod];exact ⟨state_,initial⟩
    | succ i ih=>exact (iter i (by omega) (ih (by omega))).2
  exact ⟨all_,fun i hi=>(iter i hi (all_ i hi.le)).1⟩

theorem final_count (s:Plan k) (L sum_ oldRows:Term k) (v:Fin k → ℕ) (m:ℤ → Bool) (p:Graph w g) (X:Cut w g) (o:Fin g)
    (init:State s L sum_ oldRows v m p X o (2^s.K.eval v) 0) (cap:visible X≤s.K.eval v) (height:∀b,dimension p X b≤s.H.eval v):
    Number m (sum_.eval v) (L.eval v) (Nat.card {x:Fin w → Bool//p.run (Gate.value x) o=true}):=by
  rw [←counted p X o (s.K.eval v) (s.H.eval v) cap height];exact init.global_

end Plan
end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.steps
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.final_count

