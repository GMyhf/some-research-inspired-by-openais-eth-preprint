import Paper7.CircuitOracleLanguage

/-! The completed table has at most one witness in every row. A
stage inserts at most one key and later stages target new lengths.
Both the circuit promise and unambiguous verification follow for
the original row bits. -/

namespace Paper7.CircuitLanguages.Relativized.Stage
open Hidden

def OneRow (r : Raw→Bool) := ∀n w (i : Fin (2^n)) (a b : Fin (2^w)),
  r (Coding.bits n i,Coding.bits w a)=true → r (Coding.bits n i,Coding.bits w b)=true → a=b

theorem outside (base : Raw→Bool) (u : World (2^n) (2^w)) (v : Raw)
    (different : v.1.length≠n ∨ v.2.length≠w) : install base n w u v=base v := by
  rcases different with x|y
  · simp [install,cell,Coding.key,x]
  · unfold install cell
    cases h : Coding.key n v.1 <;> simp [Coding.key,y]

theorem one_install (base : Raw→Bool) (valid : OneRow base) (n w : ℕ) (u : World (2^n) (2^w)) :
    OneRow (install base n w u) := by
  intro m t i a b ha hb
  by_cases mi : m=n
  · by_cases ti : t=w
    · subst m
      subst t
      simp only [at_target,mark,Bool.and_eq_true,beq_iff_eq] at ha hb
      exact ha.2.symm.trans hb.2
    · rw [outside _ _ _ (Or.inr (by simpa only [Coding.bits_length] using ti))] at ha hb
      exact valid _ _ i a b ha hb
  · rw [outside _ _ _ (Or.inl (by simpa only [Coding.bits_length] using mi))] at ha hb
    exact valid _ _ i a b ha hb

theorem Regime.one {P : Scheme} (R : Regime P) : OneRow R.full := by
  have finite (s : ℕ) : OneRow (R.tables s) := by
    induction s with
    | zero => intro n w i a b impossible; contradiction
    | succ s ih => exact one_install _ ih _ _ _
  intro n w i a b ha hb
  simp only [Regime.full,raw_size,Coding.bits_length] at ha hb
  exact finite _ _ _ i a b ha hb

theorem unambiguous {P : Scheme} (R : Regime P) (x : ReductionLanguages.Input) {w : ℕ} (a b : Fin w→Bool)
    (first : P.oracle R.full (raw (List.ofFn x.2) (List.ofFn a))=true)
    (second : P.oracle R.full (raw (List.ofFn x.2) (List.ofFn b))=true) : a=b := by
  rw [P.raw_bit] at first second
  let i := ExposedDigit.bitWord x.1 x.2
  have equal := R.one x.1 w i (ExposedDigit.bitWord w a) (ExposedDigit.bitWord w b)
  apply (ExposedDigit.bitWord w).injective
  exact equal (by simpa [Coding.bits,i] using first) (by simpa [Coding.bits,i] using second)

end Paper7.CircuitLanguages.Relativized.Stage
#print axioms Paper7.CircuitLanguages.Relativized.Stage.unambiguous
