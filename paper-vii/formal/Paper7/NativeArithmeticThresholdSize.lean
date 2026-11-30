import Paper7.NativeArithmeticThreshold

/-! All physical public addresses and finite input support for the
weight verifier are polynomial in the original dimensions. -/
namespace Paper7.NativeArithmeticFile.Threshold
open NativeBoolean.Evaluation

theorem parameters_bound (w n g N : ℕ) (input : n+w≤N) (code : g≤N) :
    count (n+w) g≤19*(N+1) ∧ span w (count (n+w) g)≤43*(N+1) ∧
    raw w (n+w) g≤43*(N+1)^2 ∧ bank w (n+w) g≤44*(N+1)^2 ∧
    workspace w (n+w) g≤63*(N+1)^2 := by
  have width : w≤N:=by omega
  have count_ : count (n+w) g≤19*(N+1):=by dsimp [count,base];omega
  have span_ : span w (count (n+w) g)≤43*(N+1):=by dsimp [span];omega
  have raw_ : raw w (n+w) g≤43*(N+1)^2:=by
    dsimp [raw]
    calc
      _≤(N+1)*(43*(N+1)):=Nat.mul_le_mul (by omega) span_
      _=_:=by ring
  have bank_ : bank w (n+w) g≤44*(N+1)^2:=by dsimp [bank];nlinarith only [raw_,input]
  have work_ : workspace w (n+w) g≤63*(N+1)^2:=by
    have mul_ : count (n+w) g*w≤19*(N+1)^2:=by
      calc
        _≤(19*(N+1))*(N+1):=Nat.mul_le_mul count_ (by omega)
        _=_:=by ring
    dsimp [workspace]
    omega
  exact ⟨count_,span_,raw_,bank_,work_⟩

def support (w n g N : ℕ):=workspace w (n+w) g+N+1

theorem support_bound (w n g N : ℕ) (input : n+w≤N) (code : g≤N) :
    support w n g N≤64*(N+1)^2 := by
  have h:=(parameters_bound w n g N input code).2.2.2.2
  dsimp [support]
  nlinarith only [h]

theorem support_file (w n : ℕ) (ps : List (Instruction w)) (N : ℕ) :
    (file (count (n+w) ps.length) ps).length+(n+w)≤support w n ps.length N := by
  rw [file_length]
  change bank w (n+w) ps.length≤workspace w (n+w) ps.length+N+1
  dsimp [workspace]
  omega

#print axioms parameters_bound
end Paper7.NativeArithmeticFile.Threshold
