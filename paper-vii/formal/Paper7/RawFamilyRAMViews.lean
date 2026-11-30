import Paper7.RawFamilyRAMFile

/-! The output RAM is a literal slice of the actual standard file.
The finite-coordinate array interface therefore includes every output
bit and remains meaningful beyond the printed terminal window. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open CircuitLanguages ReductionLanguages NativeBinary

def outputBase (x : Input):=x.1+1+x.1

theorem ram_view (source output : Input) (m : ℤ→Bool) (data : ∀z : ℕ,ram source output z=m z)
    (a w : ℕ):
    view (NativeBinary.memory (Fields.bits output)) (outputBase source+a) w=view m a w:=by
  simp only [view_ofFn]
  congr 1
  funext i
  simpa only [ram,outputBase,Nat.add_assoc] using data (a+i.val)

theorem array_files (F : Family k) (hk : k≤252):
    ∃D : Decider,∃out : Fin D.k,∃f : Input→Input,∃A d : ℕ,
      Preparation.PrintsWithin D out f (fun n=>A*(n+1)^d) ∧
      ∀(v : Fin k→ℕ) (xs : List Bool) (a w : ℕ),
        view (NativeBinary.memory (Fields.bits (f (binarySource hk v xs))))
          (outputBase (binarySource hk v xs)+a) w=
          view (Interpreter.rows 0 (NativeBinary.memory xs) (F.rows v)) a w:=by
  obtain ⟨D,out,f,A,d,printed,data⟩:=all_files F hk
  exact ⟨D,out,f,A,d,printed,fun v xs a w=>ram_view _ _ _ (data v xs) a w⟩

#print axioms array_files
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
