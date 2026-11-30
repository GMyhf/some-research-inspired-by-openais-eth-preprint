import Paper7.WordMultiTapeCuboidReadOnly

/-! Repeated row programs may use temporary cells after their output
window. Actual outputs in earlier windows survive the following jobs
whenever each next program preserves the prefix before its own window. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree.Windowed
open Interpreter CounterCode.Stmt.Emitter

def batch (f : ℕ→List Row) (n : ℕ):=(List.range n).flatMap f

theorem sweep (f : ℕ→List Row) (n : ℕ) (start : ℕ→ℕ) (mono : Monotone start)
    (P : ℕ→(ℤ→Bool)→Prop) (original : ℤ→Bool)
    (stable : ∀i<n,∀x y,agree (start (i+1)) x y→P i y→P i x)
    (write : ∀i<n,∀old,agree (start 0) old original→let out:=rows 0 old (f i);agree (start i) out old ∧ P i out) :
    let out:=rows 0 original (batch f n)
    agree (start 0) out original ∧ ∀i<n,P i out:=by
  have go:∀h≤n,let out:=rows 0 original (batch f h);agree (start 0) out original ∧ ∀i<h,P i out:=by
    intro h;induction h with
    | zero=>intro _;exact ⟨fun _ _=>rfl,by intro i hi;omega⟩
    | succ h ih=>
      intro amount
      have earlier:=ih (Nat.le_of_succ_le amount)
      let middle:=rows 0 original (batch f h)
      obtain ⟨keep,value⟩:=write h amount middle earlier.1
      simp only [batch,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Flat.rows_append]
      refine ⟨fun z hz=>(keep z (hz.trans_le (mono (Nat.zero_le h)))).trans (earlier.1 z hz),?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with past|rfl
      · exact stable i (past.trans amount) _ middle (fun z hz=>keep z (hz.trans_le (mono past))) (earlier.2 i past)
      · exact value
  exact go n le_rfl

end Paper7.WordSimulation.MultiTape.BooleanTree.Windowed
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Windowed.sweep
