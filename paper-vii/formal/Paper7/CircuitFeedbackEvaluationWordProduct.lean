import Paper7.CircuitFeedbackEvaluationWordSums

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
open FinitePrecision Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open scoped BigOperators

def seed (L D:Term k):Family k:=lineWrite L D (eqBit (last k) (.constant 0))
theorem seeded (L D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((seed L D).rows v);Number out (D.eval v) (L.eval v) 1 ∧ agree (D.eval v) out m:=by
  have line_:=line_result L D (eqBit (last k) (.constant 0)) v m (fun i=>(1:ℕ).testBit i) (by
    intro i _;let e:=CounterCode.Stmt.Emitter.extend v i
    have one:(1:ℕ).testBit i=decide (i=0):=Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact Nat.testBit_one_eq_true_iff_self_eq_zero)
    simpa only [e,last_value,Term.eval,one] using equality (last k) (.constant 0) e m (D.eval v))
  exact ⟨fun i=>line_.1 i.val i.isLt,line_.2⟩

theorem updated_nat (L A C D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (ax:A.eval v+L.eval v≤D.eval v) (cy:C.eval v+L.eval v≤D.eval v) (aa:Number m (A.eval v) (L.eval v) x) (cc:Number m (C.eval v) (L.eval v) y):
    let out:=rows 0 m ((NativeWordProduct.update L A C D).rows v)
    (∀j:ℕ,j<D.eval v→(j<C.eval v ∨ C.eval v+L.eval v≤j)→ out j=m j) ∧ Number out (C.eval v) (L.eval v) (x*y):=by
  obtain ⟨stay,value⟩:=NativeWordProduct.updated L A C D v m (x:Word (L.eval v)) (y:Word (L.eval v)) ax cy ((bits ..).mp aa) ((bits ..).mp cc)
  rw [←Nat.cast_mul] at value;exact ⟨stay,(bits ..).mpr value⟩

def multiply (R L A C:Term k):Family k:=
  let base:=C.plus L
  .each R (NativeWordProduct.update L.up (labelBase A.up L.up (last k)) C.up base.up)
def folded (R L A C:Term k):Family k:=.seq (seed L C) (multiply R L A C)
theorem multiplied (R L A C:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ)
    (room:A.eval v+R.eval v*L.eval v≤C.eval v) (data_:Board m (A.eval v) (R.eval v) (L.eval v) (fun i j=>(f i).testBit j)):
    let out:=rows 0 m ((folded R L A C).rows v);Number out (C.eval v) (L.eval v) (∏i∈Finset.range (R.eval v),f i) ∧ agree (C.eval v) out m:=by
  let w:=L.eval v;let c:=C.eval v;let start:=rows 0 m ((seed L C).rows v);let base:=C.plus L
  let state_:=fun i (z:ℤ→Bool)=>Number z c w (∏t∈Finset.range i,f t) ∧ agree c z m
  let I:=last k;let src:=labelBase A.up L.up I
  let body:=NativeWordProduct.update L.up src C.up base.up
  obtain ⟨one,kept⟩:=seeded L C v m
  have prior:state_ 0 start:=by simp only [state_,Finset.range_zero,Finset.prod_empty];exact ⟨one,kept⟩
  have all_:=loop R body v start state_ prior (by
    intro i hi old saved;let e:=CounterCode.Stmt.Emitter.extend v i;obtain ⟨pr,same⟩:=saved
    let y:=∏t∈Finset.range i,f t;let a:=A.eval v+i*w
    have here:src.eval e=a:=by rw [labelBase_value,Term.lifted,Term.lifted,last_value]
    have ds:base.up.eval e=c+w:=Term.lifted ..;have le:(i+1)*w≤R.eval v*w:=Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at le
    change A.eval v+R.eval v*w≤c at room
    have end_:a+w≤c:=by dsimp only [a];omega
    have ax:Number old a w (f i):=fun j=>(same _ (by have:=j.isLt;omega)).trans (data_ i hi j.val j.isLt)
    have run_:=updated_nat L.up src C.up base.up e old (f i) y
      (by rw [here,Term.lifted,ds];omega) (by rw [Term.lifted,Term.lifted,ds])
      (by simpa only [here,e,Term.lifted] using ax) (by simpa only [e,Term.lifted] using pr)
    obtain ⟨rest,word⟩:=run_
    refine ⟨?_,fun z hz=>(rest z (by rw [ds];omega) (Or.inl (by rwa [Term.lifted]))).trans (same z hz)⟩
    have res:Number (rows 0 old (body.rows e)) c w (f i*y):=by simpa only [e,Term.lifted] using word
    simpa only [Finset.prod_range_succ,show (∏t∈Finset.range i,f t)=y from rfl,Nat.mul_comm y] using res)
  simp only [folded,Family.rows,rows_append];exact all_

end Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.multiplied

