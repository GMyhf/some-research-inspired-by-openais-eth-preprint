import Paper7.NativeBinaryCopy
import Paper7.NativeFamilyWindowFile
import Paper7.CircuitLanguageResidueSlices

/-! Export a computed slice of dynamic length. Both active flags and
payload bits are generated in an actual disjoint window. Inactive
padding consumes machine time but contributes no returned file bytes. -/
namespace Paper7.NativeMeasuredSlice
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Flat Interpreter
open CircuitLanguages CircuitLanguages.Preparation

def eligible (n:Term d):Formula (d+1):=
  .branch (n.up.minus (ResidueSlices.index d)) (.constant 0) (.fixed false) (.fixed true)
def emit (src n cap base:Term d):Family d:=
  .seq (ResidueSlices.paint cap base (eligible n)) (copyTemplate n src (base.plus cap))

def Means_ (n:Term d) (v:Fin d→ℕ) (i:ℕ) (m:ℤ→Bool) (j:ℕ):Prop:=
  (eligible n).safe (extend v i) j ∧ (eligible n).value (extend v i) m=decide (i<n.eval v)
theorem elig (n:Term d) (v:Fin d→ℕ) (i:ℕ) (m:ℤ→Bool) (j:ℕ):Means_ (n:=n) v i m j:=by
  unfold Means_ eligible Formula.value Formula.safe Formula.tree
  simp only [Term.minus,Term.lifted,ResidueSlices.index,Term.eval,Bin.eval,extend,Fin.lastCases_last,Nat.sub_eq_zero_iff_le]
  split <;>rename_i h
  · rw [decide_eq_false (Nat.not_lt_of_ge h)];exact ⟨trivial,rfl⟩
  · rw [decide_eq_true (Nat.lt_of_not_ge h)];exact ⟨trivial,rfl⟩

theorem written (src n cap base:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (fits:src.eval v+n.eval v≤base.eval v):
    let out:=rows 0 m ((emit src n cap base).rows v)
    (∀i<cap.eval v,out (base.eval v+i:ℕ)=decide (i<n.eval v)) ∧
      view out (base.eval v+cap.eval v) (n.eval v)=view m (src.eval v) (n.eval v):=by
  let z:=rows 0 m ((ResidueSlices.paint cap base (eligible n)).rows v)
  have safe (i:ℕ) (_:i<cap.eval v):(eligible n).safe (extend v i) (base.eval v):=(elig n v i m (base.eval v)).1
  obtain ⟨flag,old⟩:=ResidueSlices.painted cap base (eligible n) v m safe
  simp only [emit,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  constructor
  · intro i hi
    exact (copy_other (n.eval v) _ _ _ z (.inl (Nat.add_lt_add_left hi _))).trans
      ((flag ⟨i,hi⟩).trans (elig n v i m (base.eval v)).2)
  · rw [copy_value _ _ _ _ (.inl (by omega))]
    rw [view_ofFn,view_ofFn];congr 1;funext i
    apply old;have:=i.isLt;omega

end Paper7.NativeMeasuredSlice
#print axioms Paper7.NativeMeasuredSlice.written
