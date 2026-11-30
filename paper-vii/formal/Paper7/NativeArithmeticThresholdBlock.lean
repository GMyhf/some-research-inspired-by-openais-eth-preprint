import Paper7.NativeFamilyBitBlock
import Paper7.NativeArithmeticThresholdWitness
import Paper7.NativeArithmeticThresholdSize

/-! An explicit ordinary Boolean circuit for the actual physical weight
verifier. Only the n+w original guesses are free input variables. -/
set_option maxRecDepth 10000
namespace Paper7.NativeArithmeticFile.Threshold
open NativeBinary NativeBoolean.Evaluation WordSimulation MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def block (w n : ℕ) (ps : List (Instruction w)) (N T : ℕ) : Block (Fin (n+w)) (Fin 1):=
  verifier.bitBlock (dimensions w n ps.length) (file (count (n+w) ps.length) ps) (n+w)
    (support w n ps.length N) T (NativeBoolean.Evaluation.workspace w (n+w) ps.length) (by dsimp [support];omega)

theorem block_value (w n : ℕ) (ps : List (Instruction w)) (N T : ℕ)
    (hn : n+w≤N) (hg : ps.length≤N) (x : Fin n→Bool) (y : Fin w→Bool) :
    (block w n ps N T).run (inputs x y) 0=accept w n ps T x y := by
  have bound : ∀i,dimensions w n ps.length i≤support w n ps.length N:=by
    have old : N≤support w n ps.length N:=by dsimp [support];omega
    intro i
    fin_cases i
    · exact hn.trans old
    · change w≤support w n ps.length N
      omega
    · exact hg.trans old
  exact verifier.bit_block_value (dimensions w n ps.length) (file (count (n+w) ps.length) ps) (n+w)
    (support w n ps.length N) T (NativeBoolean.Evaluation.workspace w (n+w) ps.length) _ bound (support_file w n ps N) (inputs x y)

def blockEquiv (w n : ℕ) (ps : List (Instruction w)) (N T : ℕ) (hn : n+w≤N) (hg : ps.length≤N) :
    {u:(Fin n→Bool)×(Fin w→Bool) // accept w n ps T u.1 u.2=true} ≃
      {z:Fin (n+w)→Bool // (block w n ps N T).run z 0=true} where
  toFun u:=⟨inputs u.val.1 u.val.2,by rw [block_value w n ps N T hn hg];exact u.property⟩
  invFun z:=⟨(witnessEquiv n w).symm z.val,by
    have same : inputs ((witnessEquiv n w).symm z.val).1 ((witnessEquiv n w).symm z.val).2=z.val:=
      (witnessEquiv n w).apply_symm_apply z.val
    have h:=z.property
    rw [←same,block_value w n ps N T hn hg] at h
    exact h⟩
  left_inv u:=Subtype.ext ((witnessEquiv n w).symm_apply_apply u.val)
  right_inv z:=Subtype.ext ((witnessEquiv n w).apply_symm_apply z.val)

theorem block_count (w n : ℕ) (ps : List (Instruction w)) (N T : ℕ) (hn : n+w≤N) (hg : ps.length≤N) :
    Nat.card {z:Fin (n+w)→Bool // (block w n ps N T).run z 0=true}=acceptingCount w n ps T :=
  (Nat.card_congr (blockEquiv w n ps N T hn hg)).symm

theorem block_size : ∃K : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N T : ℕ),
    n+w≤N → ps.length≤N → (block w n ps N T).gates≤K*(64*(N+1)^2+T+1)^3 := by
  obtain ⟨K,price⟩:=verifier.bit_block_polynomial
  refine ⟨K,?_⟩
  intro w n ps N T hn hg
  have actual:=price (dimensions w n ps.length) (file (count (n+w) ps.length) ps) (n+w)
    (support w n ps.length N) T (NativeBoolean.Evaluation.workspace w (n+w) ps.length) (by dsimp [support];omega)
  apply actual.trans
  gcongr
  exact support_bound w n ps.length N hn hg

#print axioms block_count
#print axioms block_size
end Paper7.NativeArithmeticFile.Threshold
