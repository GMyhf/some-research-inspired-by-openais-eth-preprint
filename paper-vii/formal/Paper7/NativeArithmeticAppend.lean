import Paper7.NativeArithmeticFile

namespace Paper7.NativeArithmeticFile
open FinitePrecision

theorem run_append (base : ℕ) (ps qs : List (Instruction w)) (s : ℕ→Word w) :
    run base (ps++qs) s=run (base+ps.length) qs (run base ps s) := by
  induction ps generalizing base s with
  | nil=>rfl
  | cons p ps ih=>
    simp only [List.cons_append,run,List.length_cons,ih]
    congr 1
    omega

theorem valid_append (base : ℕ) (ps qs : List (Instruction w)) :
    Valid base (ps++qs) ↔ Valid base ps ∧ Valid (base+ps.length) qs := by
  induction ps generalizing base with
  | nil=>simp only [List.nil_append,Valid,List.length_nil,Nat.add_zero,true_and]
  | cons p ps ih=>
    simp only [List.cons_append,Valid,List.length_cons,ih]
    have h:base+1+ps.length=base+(ps.length+1):=by omega
    rw [h]
    tauto

#print axioms run_append
end Paper7.NativeArithmeticFile
