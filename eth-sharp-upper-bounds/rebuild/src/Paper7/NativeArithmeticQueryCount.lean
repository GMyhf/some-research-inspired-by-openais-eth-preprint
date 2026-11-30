import Paper7.NativeArithmeticQueryDescription
import Paper7.NativeArithmeticThresholdWitness

/-! The generated native query has exactly the original choice suffix.
Its real public arithmetic-file prefix is fixed, and no public byte
is counted as a new free choice. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open NativeBinary FinitePrecision
open scoped BigOperators

def rawBits (w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (z : Fin (n+w)→Bool):=
  fileBits (BooleanInput.data w (n+w) ps z) (inputTerm.eval (values w n ps.length N))
    (data_length w n ps N z)

def nativeValue (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (z : Fin (n+w)→Bool) : Word 1:=
  NativeBoolean.run (description C e w n ps.length N).body
    (NativeBoolean.initial (NativeBoolean.inputPorts (description C e w n ps.length N).inputs) (rawBits w n ps N z)) 0

theorem native_value (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ)
    (hn : n+w≤N) (hg : ps.length≤N) (x : Fin n→Bool) (y : Fin w→Bool) :
    nativeValue C e w n ps N (inputs x y)=NativeBoolean.bit (accept w n ps (C*(N+1)^e) x y):=
  original C e w n ps N hn hg x y

theorem bit_one (b : Bool) : (NativeBoolean.bit b:Word 1)=1 ↔ b=true := by
  cases b
  · change ((0:Word 1)=1 ↔ false=true)
    constructor
    · intro h
      have neq : (0:Word 1)≠1:=by decide
      exact False.elim (neq h)
    · intro h;cases h
  · simp [NativeBoolean.bit]

noncomputable def nativeCount (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ):=
  Nat.card {z:Fin (n+w)→Bool // nativeValue C e w n ps N z=1}

def nativeEquiv (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (hn : n+w≤N) (hg : ps.length≤N) :
    {u:(Fin n→Bool)×(Fin w→Bool) // accept w n ps (C*(N+1)^e) u.1 u.2=true} ≃
      {z:Fin (n+w)→Bool // nativeValue C e w n ps N z=1} where
  toFun u:=⟨inputs u.val.1 u.val.2,by rw [native_value C e w n ps N hn hg,bit_one];exact u.property⟩
  invFun z:=⟨(witnessEquiv n w).symm z.val,by
    have same : inputs ((witnessEquiv n w).symm z.val).1 ((witnessEquiv n w).symm z.val).2=z.val:=
      (witnessEquiv n w).apply_symm_apply z.val
    have h:=z.property
    rw [←same,native_value C e w n ps N hn hg,bit_one] at h
    exact h⟩
  left_inv u:=Subtype.ext ((witnessEquiv n w).symm_apply_apply u.val)
  right_inv z:=Subtype.ext ((witnessEquiv n w).apply_symm_apply z.val)

theorem native_count (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (hn : n+w≤N) (hg : ps.length≤N) :
    nativeCount C e w n ps N=acceptingCount w n ps (C*(N+1)^e):=
  (Nat.card_congr (nativeEquiv C e w n ps N hn hg)).symm

theorem weighted_native : ∃C e : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
    n+w≤N → ps.length≤N → Valid (NativeBoolean.Evaluation.base (n+w)) ps →
    ∀f : (Fin n→Bool)→Word w,(∀x y,value w n ps x y=f x) →
      nativeCount C e w n ps N=∑x,(f x).val ∧ (nativeCount C e w n ps N:Word w)=∑x,f x:=by
  obtain ⟨C,e,works⟩:=weighted_uniform
  refine ⟨C,e,?_⟩
  intro w n ps N hn hg valid f meaning
  rw [native_count C e w n ps N hn hg]
  exact works w n ps N hn hg valid f meaning

#print axioms weighted_native
end Paper7.NativeArithmeticFile.Threshold.Query
