import Paper7.CircuitFeedbackEvaluationSample

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def collection (R D:Term k) (s:Point (k+1)):Family k:=
  let at_:=D.up.plus (last k)
  .each R (.seq (Point.trial s) (gateTemplate s.flag s.flag at_ (fun b _=>b)))
theorem collected (R D:Term k) (s:Point (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (data_:∀i<R.eval v,let e:=CounterCode.Stmt.Emitter.extend v i;D.eval v+R.eval v≤s.work.eval e ∧ Point.Sizes s e w g ∧
      (∀old,agree (D.eval v) old m→Point.Data s e old p X (region w g i) o a r) ∧ visible X≤s.K.eval e ∧
      dimension p X (region w g i)≤s.H.eval e ∧ r<2^s.H.eval e):
    let out:=rows 0 m ((collection R D s).rows v);Line out (D.eval v) (R.eval v) (fun i=>vote p X o (region w g i) a r) ∧ agree (D.eval v) out m:=by
  let at_:=D.up.plus (last k);let body:=Family.seq (Point.trial s) (gateTemplate s.flag s.flag at_ (fun b _=>b))
  let answers:=fun i _j:ℕ=>vote p X o (region w g i) a r
  have all_:=batch R body v m (D.eval v) 1 answers (by
    intro i hi old kept;let e:=CounterCode.Stmt.Emitter.extend v i;obtain ⟨room,dims,raw,cap,dim,small⟩:=data_ i hi
    change D.eval v+R.eval v≤s.work.eval e at room
    have past:agree (D.eval v) old m:=fun t ht=>kept _ (by omega)
    obtain ⟨res,stay⟩:=Point.sampled s e old p X (region w g i) o a r dims (raw old past) cap dim small
    let mid:=rows 0 old ((Point.trial s).rows e)
    have dest:at_.eval e=D.eval v+i:=by change D.up.eval e+(last k).eval e=_;rw [Term.lifted,last_value]
    have out (j:ℕ):rows 0 old (body.rows e) j=if j=D.eval v+i then mid (s.flag.eval e) else mid j:=by
      simp only [body,Family.rows,rows_append,Search.gateAt,dest];rfl
    refine ⟨?_,?_⟩
    · intro j hj;have zero:j=0:=by omega
      simp only [zero,Nat.mul_one,Nat.add_zero]
      change rows 0 old (body.rows e) (D.eval v+i:ℕ)=_;rw [out,if_pos rfl];exact res
    · intro j hj;change j<D.eval v+i*1 at hj;change rows 0 old (body.rows e) j=old j;rw [out,if_neg (by omega)];apply stay;omega)
  exact ⟨fun i hi=>by simpa only [Nat.mul_one,Nat.add_zero,answers] using all_.1 i hi 0 (by decide),all_.2⟩

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.collected

