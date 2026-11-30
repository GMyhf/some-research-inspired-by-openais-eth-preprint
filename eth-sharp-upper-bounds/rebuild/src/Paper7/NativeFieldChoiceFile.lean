import Paper7.NativeFieldChoice
import Paper7.RawFamilyRAMViews

/-! A true ordinary binary-file transducer reads a bounded integer
parameter from source bits and executes the corresponding fixed program.
Its cost is polynomial in the full supplied source, with no private
digit, value table, register bound or choice supplied as advice. -/
namespace Paper7.NativeFieldChoice
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter CircuitLanguages

theorem binary_file (F:Family (k+1)) (s N a live:Term k) (hk:k≤252):
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun n=>A*(n+1)^c) ∧
      ∀(v:Fin k→ℕ) (xs:List Bool) (x j w:ℕ),N.eval v≤2^(s.eval v+1) → x<N.eval v →
        view (NativeBinary.memory xs) (a.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) x []).reverse →
        j+w≤live.eval v+1 →
        let source:=RawFamily.binarySource hk v xs
        view (NativeBinary.memory (Fields.bits (compute source))) (RawFamily.outputBase source+j) w=
          view (rows 0 (NativeBinary.memory xs) (F.rows (extend v x))) j w:=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files (code F s N a live) hk
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro v xs x j w width chosen input span
  dsimp only
  rw [values v xs j w]
  apply view_congr
  intro i hi
  apply value F s N a live v x (NativeBinary.memory xs) width chosen input
  have bound:=live_bound F N live v
  omega

#print axioms binary_file
end Paper7.NativeFieldChoice
