import Paper7.QuadraticVerifierPhysicalGateWindow
import Paper7.QuadraticVerifierPhysicalGateChoice
import Paper7.NativeFamilyGuardTemplate

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def maximumSlots (N : ℕ):=(N+1+1)*((polyCells (N+N)+3)*2)
theorem maximum_eq (N : Term k) (v : Fin k→ℕ):(common N).eval v=maximumSlots (N.eval v):=by
  unfold common;rw [counts];rfl
def Source.Original (s : Source w g) (m : ℤ→Bool):Prop:=agree s.prefix_ m (memory (listedFile s))
def Source.Found (s : Source w g) (m : ℤ→Bool):Prop:=textAt m (s.prefix_+1) (maximumSlots s.prefix_)=s.records

theorem same_text (m p : ℤ→Bool) (a n h : ℕ) (tight : a+2*n≤h) (same : agree h p m):textAt p a n=textAt m a n:=by
  apply text_equal;intro i hi;unfold item;rw [same (a+i*2) (by omega),same (a+i*2+1) (by omega)]

def attempt (N W G T B : Term k):Family k:=
  let flag:=flagAt N
  .seq (check N W G T B flag) (NativeFamilyGuard.template (harvest N W G T B) flag)

theorem single (N W G T B : Term k) (v : Fin k→ℕ) (s : Source w g) (sz:N.eval v=s.prefix_):
    Transfer (attempt N W G T B) v s.Original s.Found (s.Named (W.eval v) (G.eval v) (T.eval v) (B.eval v)):=by
  intro m raw
  let tag:=flagAt N;let F:=harvest N W G T B
  let checked:=rows 0 m ((check N W G T B tag).rows v)
  let plain:=rows 0 checked (F.rows v)
  let next_:=rows 0 checked ((NativeFamilyGuard.template F tag).rows v)
  have ⟨p,h,_⟩:=bounds N v;have capacity:=maximum_eq N v
  have z:s.prefix_≤tag.eval v:=by change _≤(flagAt N).eval v;omega
  have tight:s.prefix_+1+2*maximumSlots s.prefix_≤tag.eval v:=by change _≤(flagAt N).eval v;rw [h,p,capacity,sz]
  have checked_:=testing N W G T B tag v m s sz (sz ▸ z) (original_headers s m raw)
  have safe:s.Original checked:=fun i hi=>(checked_.2 i (hi.trans_le z)).trans (raw i hi)
  have step (j : ℕ) (hj:j<tag.eval v):next_ j=if checked (tag.eval v) then plain j else checked j:=by
    apply NativeFamilyGuard.executed
    change j<(NativeFamilyBounds.feeTerm _ _).eval v+(tag.eval v+1);omega
  change s.Original (rows 0 m ((attempt N W G T B).rows v)) ∧ (s.Found m ∨ s.Named (W.eval v) (G.eval v) (T.eval v) (B.eval v)→s.Found (rows 0 m ((attempt N W G T B).rows v)))
  simp only [attempt,Family.rows,rows_append]
  change s.Original next_ ∧ (s.Found m ∨ s.Named (W.eval v) (G.eval v) (T.eval v) (B.eval v)→s.Found next_)
  by_cases fired:checked (tag.eval v)=true
  · have correct:=checked_.1.mp fired
    obtain ⟨data,keep⟩:=actual_window N W G T B v checked s correct sz safe
    have copied:agree (tag.eval v) next_ plain:=by intro i hi;simpa only [fired,if_true] using step i hi
    have saved:s.Found plain:=by simpa only [Source.Found,p,capacity,sz] using data
    exact ⟨fun i hi=>(copied i (hi.trans_le z)).trans ((keep i (hi.trans_eq sz.symm)).trans (safe i hi)),
      fun _=>(same_text plain next_ _ _ _ tight copied).trans saved⟩
  · have copied:agree (tag.eval v) next_ m:=by intro i hi;exact (by simpa only [fired,if_false] using step i hi : next_ i=checked i).trans (checked_.2 i hi)
    exact ⟨fun i hi=>(copied i (hi.trans_le z)).trans (raw i hi),fun h=>by
      rcases h with known|new_
      · exact (same_text m next_ _ _ _ tight copied).trans known
      · exact (fired (checked_.1.mpr new_)).elim⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.single
