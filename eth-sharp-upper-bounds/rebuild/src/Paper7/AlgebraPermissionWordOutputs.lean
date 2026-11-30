import Paper7.AlgebraPermissionCoordinateMachine

/-! A real address-ordered file writes the next complete word and
preserves the earlier prefix. Every earlier output survives the entire
scan. The premise is the semantics of each concrete row block. -/
namespace Paper7.PermissionWordOutputs
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision
theorem scan (w d n:ℕ) (m:ℤ→Bool) (stage:ℕ→List Row) (val:ℕ→Word w)
    (step:∀i,i<n → ∀b:ℤ→Bool,(∀j:ℕ,j<d → b j=m j) →
      let a:=rows 0 b (stage i)
      (∀j:ℕ,j<d+w*i → a j=b j) ∧ view a (d+w*i) w=encode w (val i)):
    let out:=rows 0 m ((List.range n).flatMap stage)
    (∀j:ℕ,j<d → out j=m j) ∧ ∀i,i<n → view out (d+w*i) w=encode w (val i):=by
  induction n with
  | zero=>simp [rows]
  | succ n ih=>
    let b:=rows 0 m ((List.range n).flatMap stage)
    have prev:=ih (fun i hi=>step i (by omega))
    obtain ⟨keep,done_⟩:=step n (by omega) b prev.1
    dsimp only;simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(keep j (by omega)).trans (prev.1 j hj),?_⟩
    intro i hi;by_cases last:i=n
    · subst i;exact done_
    · have low:i<n:=by omega
      have room:d+w*i+w≤d+w*n:=by have a:=Nat.mul_le_mul_left w low;rw [Nat.mul_succ] at a;omega
      exact (below_view b _ _ _ w keep room).trans (prev.2 i low)

#print axioms scan
end Paper7.PermissionWordOutputs
