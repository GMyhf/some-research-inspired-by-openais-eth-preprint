import Paper7.NativeArithmeticBooleanUniform

/-! Every original file and Boolean input cell is retained throughout
the complete arbitrary-file computation, including scratch reuse. -/
namespace Paper7.NativeArithmeticFile
open NativeBinary WordSimulation.MultiTape Interpreter Flat

theorem code_old (w count bank workspace n pos base : ℕ) (m : ℤ→Bool)
    (room : bank≤workspace) (j : ℕ) (hj : j<bank) :
    rows 0 m (codeRows w count bank workspace n pos base) j=m j := by
  induction n generalizing pos base m with
  | zero=>rfl
  | succ n ih=>
    rw [codeRows,rows_append,ih (pos+span w count) (base+1)]
    exact gate_old w count bank (pos+4) (pos+4+count) (pos+4+2*count) pos workspace (bank+base*w) m j
      (hj.trans_le room) (Or.inl (hj.trans_le (Nat.le_add_right _ _)))

end Paper7.NativeArithmeticFile
namespace Paper7.NativeBoolean.Evaluation
open NativeBinary WordSimulation.MultiTape Interpreter Flat NativeArithmeticFile

theorem program_old (w n g : ℕ) (m : ℤ→Bool) (j : ℕ) (hj : j<bank w n g) :
    rows 0 m (program w n g) j=m j := by
  have room : bank w n g≤workspace w n g:=Nat.le_add_right _ _
  rw [program,rows_append,code_old w (count n g) (bank w n g) (workspace w n g) g 0 (base n) _ room j hj]
  exact initialize_old w (bankSources (raw w n g) n) (bank w n g) m j hj

#print axioms program_old
end Paper7.NativeBoolean.Evaluation
