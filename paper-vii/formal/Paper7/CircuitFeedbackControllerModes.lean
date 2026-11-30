import Paper7.CircuitFeedbackControllerLayout
import Paper7.NativeFamilyGuardTemplate

namespace Paper7.CircuitBlocks.Feedback.Controller
open NativeBinary CircuitLanguages.Preparation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def mark (flag dest:Term k) (flip:Bool):Family k:=gateTemplate flag flag dest (fun x _=>if flip then !x else x)
def choose (yes no_:Family k) (flag cap:Term k):Family k:=
  .seq (mark flag cap false) (.seq (NativeFamilyGuard.template yes cap) (.seq (mark flag cap true) (NativeFamilyGuard.template no_ cap)))
theorem tag (flag cap:Term k) (flip:Bool) (v:Fin k→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((mark flag cap flip).rows v);out (cap.eval v)=(if flip then !(m (flag.eval v)) else m (flag.eval v)) ∧ agree (cap.eval v) out m:=by
  have run_ (j:ℕ):rows 0 m ((mark flag cap flip).rows v) j=(if j=cap.eval v then (if flip then !(m (flag.eval v)) else m (flag.eval v)) else m j):=Search.gateAt ..
  exact ⟨by rw [run_,if_pos rfl],fun i hi=>by rw [run_,if_neg (Nat.ne_of_lt hi)]⟩

theorem gateLow (F:Family k) (cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):∀j<cap.eval v,rows 0 m ((NativeFamilyGuard.template F cap).rows v) j=(if m (cap.eval v) then rows 0 m (F.rows v) j else m j):=by
  intro j hj;apply NativeFamilyGuard.executed;change j<(NativeFamilyBounds.feeTerm _ _).eval v+(cap.eval v+1);omega

theorem no_run (yes no_:Family k) (flag cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (low:flag.eval v<cap.eval v) (off:m (flag.eval v)=false):
    let out:=rows 0 m ((choose yes no_ flag cap).rows v)
    ∃z,agree (cap.eval v) z m ∧ agree (cap.eval v) out (rows 0 z (no_.rows v)):=by
  let m1:=rows 0 m ((mark flag cap false).rows v);let m2:=rows 0 m1 ((NativeFamilyGuard.template yes cap).rows v);let m3:=rows 0 m2 ((mark flag cap true).rows v)
  obtain ⟨tag1,s1⟩:=tag flag cap false v m
  have no1:m1 (cap.eval v)=false:=tag1.trans off
  have s2:agree (cap.eval v) m2 m1:=fun i hi=>by rw [show m2 i=_ from gateLow yes cap v m1 i hi,no1];rfl
  obtain ⟨tag2,s3⟩:=tag flag cap true v m2
  have no2:m2 (flag.eval v)=false:=(s2 _ low).trans ((s1 _ low).trans off)
  have yes2:m3 (cap.eval v)=true:=by change m3 (cap.eval v)=!false;rw [←no2];exact tag2
  simp only [choose,Family.rows,rows_append]
  refine ⟨m3,fun i hi=>(s3 i hi).trans ((s2 i hi).trans (s1 i hi)),?_⟩
  intro i hi;change rows 0 m3 ((NativeFamilyGuard.template no_ cap).rows v) i=_;rw [gateLow no_ cap v m3 i hi,yes2];rfl

theorem yes_run (yes no_:Family k) (flag cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (low:flag.eval v<cap.eval v) (on_:m (flag.eval v)=true)
    (retained:∀z,agree (cap.eval v) z m → rows 0 z (yes.rows v) (flag.eval v)=true):
    let out:=rows 0 m ((choose yes no_ flag cap).rows v)
    ∃z,agree (cap.eval v) z m ∧ agree (cap.eval v) out (rows 0 z (yes.rows v)):=by
  let m1:=rows 0 m ((mark flag cap false).rows v);let m2:=rows 0 m1 ((NativeFamilyGuard.template yes cap).rows v);let m3:=rows 0 m2 ((mark flag cap true).rows v)
  obtain ⟨tag1,s1⟩:=tag flag cap false v m
  have yes1:m1 (cap.eval v)=true:=tag1.trans on_
  have s2:agree (cap.eval v) m2 (rows 0 m1 (yes.rows v)):=fun i hi=>by rw [show m2 i=_ from gateLow yes cap v m1 i hi,yes1];rfl
  obtain ⟨tag2,s3⟩:=tag flag cap true v m2
  have yes2:m2 (flag.eval v)=true:=(s2 _ low).trans (retained m1 s1)
  have no2:m3 (cap.eval v)=false:=by change m3 (cap.eval v)=!true;rw [←yes2];exact tag2
  simp only [choose,Family.rows,rows_append]
  refine ⟨m1,s1,?_⟩
  intro i hi;change rows 0 m3 ((NativeFamilyGuard.template no_ cap).rows v) i=_
  rw [gateLow no_ cap v m3 i hi,no2];exact (s3 i hi).trans (s2 i hi)

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.no_run
#print axioms Paper7.CircuitBlocks.Feedback.Controller.yes_run

