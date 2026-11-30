import Paper7.CircuitLanguageResidueDigits

/-! Check that an arbitrarily wide, possibly noncanonical numeric field
represents the actual candidate length. Padded comparison checks all
input bits and all possible nonzero bits of the public integer. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueDeclared
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open ResidueVerdict

def compare_ (s n a h d : Term k):Formula k:=
  let i:=ResidueSlices.index k
  every (next s) (Formula.binary (· == ·) (ResidueSlices.takeBit a.up h.up i) (ResidueDigits.label n.up d.up i))
def code (s n a h b : Term k):Family k:=
  let u:=ResidueDigits.limit s n b
  copyBack (.seq (ResidueDigits.code s n b) ((compare_ s n a h (ResidueDigits.place s n b)).source u)) u b

theorem compared (s n a h d : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bounds : a.eval v+h.eval v≤s.eval v)
    (small : n.eval v≤s.eval v)
    (digits : ∀i : Fin (s.eval v+1),n.eval v≠0→m (d.eval v+i:ℕ)=(n.eval v).testBit i):
    (compare_ s n a h d).value v m=true ↔ ResidueSlices.number m (a.eval v) (h.eval v)=n.eval v:=by
  rw [compare_,every_iff]
  have meanings (j : ℕ) (fit : j<s.eval v+1) :
      (Formula.binary (· == ·) (ResidueSlices.takeBit a.up h.up (ResidueSlices.index k))
        (ResidueDigits.label n.up d.up (ResidueSlices.index k))).value (extend v j) m=true ↔
      (ResidueSlices.number m (a.eval v) (h.eval v)).testBit j=(n.eval v).testBit j:=by
    rw [Formula.binary_value,ResidueSlices.digit,ResidueDigits.label_bit]
    · simp only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last,beq_iff_eq]
    · simpa only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using digits ⟨j,fit⟩
  change (∀i,i<s.eval v+1→_ )↔_
  constructor
  · intro all_;apply Nat.eq_of_testBit_eq;intro j
    by_cases low:j<s.eval v+1
    · exact (meanings _ low).mp (all_ j low)
    · have high_ := Nat.pow_le_pow_right (by decide : 0<2) (show s.eval v+1≤j by omega)
      have left_ : ResidueSlices.number m (a.eval v) (h.eval v)<2^(s.eval v+1):=
        (FiniteThreshold.number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have right_ : n.eval v<2^(s.eval v+1):=(Nat.lt_succ_of_le small).trans Nat.lt_two_pow_self
      rw [Nat.testBit_lt_two_pow (left_.trans_le high_),Nat.testBit_lt_two_pow (right_.trans_le high_)]
  · intro eq i hi;apply (meanings i hi).mpr;rw [eq]

theorem result (s n a h b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (bounds : a.eval v+h.eval v≤s.eval v)
    (small : n.eval v≤s.eval v) (fit : s.eval v≤b.eval v) :
    Works (s.eval v) (code s n a h b) b v raw (decide (ResidueSlices.number raw (a.eval v) (h.eval v)=n.eval v)):=by
  let d:=ResidueDigits.place s n b
  let u:=ResidueDigits.limit s n b
  let f:=compare_ s n a h d
  obtain ⟨cap,above⟩:=ResidueDigits.space s n b v
  change d.eval v+(s.eval v+1)≤u.eval v at cap
  change b.eval v<u.eval v at above
  have safe : f.safe v (u.eval v):=by
    apply every_safe;intro i hi
    change i<s.eval v+1 at hi
    constructor
    · apply ResidueSlices.digit_safe;simp only [Term.lifted];omega
    · apply ResidueDigits.label_safe;simp only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last];omega
  apply back;intro m input
  let M:=rows 0 m ((ResidueDigits.code s n b).rows v)
  obtain ⟨digits,old⟩:=ResidueDigits.actual s n b v m
  have eq: ResidueSlices.number M (a.eval v) (h.eval v)=ResidueSlices.number raw (a.eval v) (h.eval v):=by
    apply congrArg FiniteThreshold.number;funext i;have ih:=i.isLt
    exact (old _ (by omega)).trans (input _ (by omega))
  have meaning : f.value v M=decide (ResidueSlices.number raw (a.eval v) (h.eval v)=n.eval v):=by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,←eq];exact compared s n a h d v M bounds small digits
  obtain ⟨bit,prev⟩:=formula (u.eval v) f u v M safe le_rfl M (fun _ _=>rfl)
  simp only [Family.rows,rows_append]
  exact ⟨bit.trans meaning,fun j lo=>(prev j (by omega)).trans (old j lo.le)⟩
end Paper7.CircuitLanguages.Preparation.ResidueDeclared
#print axioms Paper7.CircuitLanguages.Preparation.ResidueDeclared.result

