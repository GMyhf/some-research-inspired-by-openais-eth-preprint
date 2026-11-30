import Paper7.CircuitLanguageExplicitStack
import Paper7.CircuitLanguageExplicitProgram
import Paper7.QuadraticVerifierPhysicalGateQueries

/-! A variable number of equal-width frames are produced by one fixed template.
Each pass revisits the original tape and preserves every completed frame. -/
namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def LoopInvariant (N : ℕ) (v : Fin k→ℕ) (F : Family (k+1)) (P : ℕ→(ℤ→Bool)→Prop):Prop:=
  ∀i<N,∀m,P i m→P (i+1) (rows 0 m (F.rows (CounterCode.Stmt.Emitter.extend v i)))
theorem loop (N : Term k) (F : Family (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (P : ℕ→(ℤ→Bool)→Prop)
    (start : P 0 m) (step_ : LoopInvariant (N.eval v) v F P):P (N.eval v) (rows 0 m ((Family.each N F).rows v)):=by
  let f:=fun i=>F.rows (CounterCode.Stmt.Emitter.extend v i)
  have go (j : ℕ) (size : j≤N.eval v):P j (rows 0 m ((List.range j).flatMap f)):=by
    induction j with
    | zero=>exact start
    | succ j ih=>rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append];exact step_ j (by omega) _ (ih (by omega))
  exact go _ le_rfl

def Frames (m : ℤ→Bool) (b width n : ℕ) (f : ℕ→ℕ→Bool) (out : ℤ→Bool):Prop:=
  (∀i<n,∀j<width,out (b+i*width+j:ℕ)=f i j) ∧ agree b out m
theorem batch (N : Term k) (F : Family (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (b width : ℕ) (f : ℕ→ℕ→Bool)
    (step_ : ∀i<N.eval v,∀old,agree b old m→
      let out:=rows 0 old (F.rows (CounterCode.Stmt.Emitter.extend v i))
      (∀j<width,out (b+i*width+j:ℕ)=f i j) ∧ agree (b+i*width) out old):
    Frames m b width (N.eval v) f (rows 0 m ((Family.each N F).rows v)):=by
  apply loop N F v m (Frames m b width · f)
  · exact ⟨fun i hi=>by omega,fun _ _=>rfl⟩
  · intro i hi old prev
    obtain ⟨new_,keep⟩:=step_ i hi old prev.2
    constructor
    · intro h hh j hj
      by_cases eq:h=i
      · subst h;exact new_ j hj
      · have earlierIndex : Nat.succ h ≤ i := by omega
        have prior : b+h*width+j<b+i*width:=by
          have z:=Nat.mul_le_mul_right width earlierIndex;rw [Nat.succ_mul] at z;omega
        exact (keep _ prior).trans (prev.1 h (by omega) j hj)
    · exact fun j hj=>(keep j (by omega)).trans (prev.2 j hj)

def stamp (T G B a b : Term k):Family k:=
  let s:=CircuitLanguages.Preparation.ResidueSlices.index k
  let j:=CircuitLanguages.Preparation.ResidueSlices.index (k+1)
  let from_:=a.up.plus (s.times B.up)
  let dst:=b.up.plus (s.times G.up)
  .each T (.each G.up ((CircuitLanguages.Preparation.ExplicitStack.Test.declared from_.up B.up.up j).code (dst.up.plus j)))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.batch
