import Paper7.NativeHermiteExpressionRun

namespace Paper7.NativeHermiteMachine
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def triple (p q r:Recipe k) (a:Term k):Family k:=
  .seq (p.program a) (.seq (q.program (addi a 1)) (r.program (addi a 2)))

theorem triple_values (p q r:Recipe k) (a:Term k) (v:Fin k→ℕ) (s:ℕ→ℤ)
    (zero:s 0=0) (one:s 1=1) (two:2≤a.eval v)
    (pc:p.Legal v (a.eval v)) (qc:q.Legal v (a.eval v)) (rc:r.Legal v (a.eval v)):
    let D:=a.eval v;let out:=integerRun ((triple p q r a).rows v) s
    Preserves s out D ∧ out D=p.value v s ∧ out (D+1)=q.value v s ∧ out (D+2)=r.value v s:=by
  let D:=a.eval v;let x:=integerRun ((p.program a).rows v) s;let y:=integerRun ((q.program (addi a 1)).rows v) x
  have init:=p.computed a v s s D zero one two le_rfl pc (fun _ _=>rfl)
  have next:=q.computed (addi a 1) v s x D zero one two (by change D≤D+1;omega) qc init.1
  have done_:=r.computed (addi a 2) v s y D zero one two (by change D≤D+2;omega) rc (trans_keep init.1 next.1 (by change D≤D+1;omega))
  simp only [triple,Family.rows,appended]
  refine ⟨trans_keep (trans_keep init.1 next.1 (by change D≤D+1;omega)) done_.1 (by change D≤D+2;omega),?_,?_,done_.2⟩
  · exact (done_.1 D (by change D<D+2;omega)).trans ((next.1 D (by change D<D+1;omega)).trans init.2)
  · exact (done_.1 (D+1) (by change D+1<D+2;omega)).trans next.2

def runThree (p q r:Recipe k) (a w:Term k):Family k:=lower (triple p q r a) w (addi a 3)
theorem three_words (p q r:Recipe k) (a w:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (s:ℕ→ℤ)
    (zero:s 0=0) (one:s 1=1) (two:2≤a.eval v)
    (seed:State (w.eval v) ((registerCount (triple p q r a) (addi a 3)).eval v) ram s)
    (pc:p.Legal v (a.eval v)) (qc:q.Legal v (a.eval v)) (rc:r.Legal v (a.eval v)):
    let D:=a.eval v;let W:=w.eval v;let out:=rows 0 ram ((runThree p q r a w).rows v)
    (∀i,D>i → view out (W*i) W=encode W (s i:Word W)) ∧
      view out (W*D) W=encode W (p.value v s:Word W) ∧
      view out (W*(D+1)) W=encode W (q.value v s:Word W) ∧
      view out (W*(D+2)) W=encode W (r.value v s:Word W):=by
  let F:=triple p q r a;let B:=(registerCount F (addi a 3)).eval v;let D:=a.eval v
  have bound:D+3<B:=by
    change D+3<(NativeFamilyBounds.feeTerm (NativeFamilyGuard.parameters k) (NativeFamilyBounds.familyFee F)).eval v+(D+3+1)
    omega
  have work:=lowered F w (addi a 3) v ram s seed
  obtain ⟨prior,x,y,z⟩:=triple_values p q r a v s zero one two pc qc rc
  exact ⟨fun i hi=>(work i (by omega)).trans (congrArg (fun z:ℤ=>encode (w.eval v) (z:Word (w.eval v))) (prior i hi)),
    x ▸ work D (by omega),y ▸ work (D+1) (by omega),z ▸ work (D+2) (by omega)⟩
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.three_words
