import Paper7.CircuitLanguageResidueSlices
import Paper7.CircuitLanguageResidueReadback
import Paper7.ReductionVerifierModel

/-! The nested ordinary verifier receives the exact self-delimiting
pair of the guessed YES string and its original witness. Its raw data
words can begin at distinct positions on the outer certificate tape. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueInner
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

def length_ (n w : Term k):=(ResidueVerdict.next n).plus (n.plus w)
def digit (n a c i : Term k):Formula k:=
  let first:=ResidueVerdict.next n
  let last_:=first.plus n
  .branch ((ResidueVerdict.next i).minus n) (.constant 0) (.fixed true)
    (.branch i n (.fixed false) (.branch ((ResidueVerdict.next i).minus last_) (.constant 0)
      (.bit (a.plus (i.minus first))) (.bit (c.plus (i.minus last_)))))

def addressBit (raw : ℤ→Bool) (n a c j : ℕ):Bool:=
  if j<n then true else if j=n then false else if j<(n+1)+n then raw (a+(j-(n+1)):ℕ) else raw (c+(j-((n+1)+n)):ℕ)

theorem digit_value (n a c i : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) :
    (digit n a c i).value v raw=addressBit raw (n.eval v) (a.eval v) (c.eval v) (i.eval v):=by
  simp only [digit,UniformTableau.branch_value,ResidueVerdict.next,Term.minus,Term.plus,Term.eval,Bin.eval,
    Nat.sub_eq_zero_iff_le,Nat.succ_le_iff,UniformTableau.bit_value,addressBit]
  split <;> (try split) <;> (try split) <;> rfl

theorem pair_digit (raw : ℤ→Bool) (n w a c : ℕ) (i : Fin ((n+1)+(n+w))) :
    (pair ⟨n,ResidueSlices.rawBits raw a n⟩ (ResidueSlices.rawBits raw c w)).2 i=addressBit raw n a c i.val:=by
  refine Fin.addCases ?_ ?_ i
  · intro j;refine Fin.lastCases ?_ (fun h=>?_) j
    · simp [pair,addressBit]
    · simp [pair,addressBit,h.isLt]
  · intro j;refine Fin.addCases ?_ ?_ j
    · intro y;have ly:=y.isLt
      simp [pair,Fin.append,addressBit,ResidueSlices.rawBits,show ¬n+1+y.val<n by omega,show n+1+y.val≠n by omega,
        show n+1+y.val<n+1+n by omega]
    · intro z
      simp [pair,Fin.append,addressBit,ResidueSlices.rawBits,show ¬n+1+(n+z.val)<n by omega,show n+1+(n+z.val)≠n by omega,
        show ¬n+1+(n+z.val)<n+1+n by omega]

theorem digit_safe (n w a c i : Term k) (v : Fin k→ℕ) (B : ℕ)
    (left_ : a.eval v+n.eval v≤B) (right_ : c.eval v+w.eval v≤B) (valid : i.eval v<(length_ n w).eval v):
    (digit n a c i).safe v B:=by
  change i.eval v<(n.eval v+1)+(n.eval v+w.eval v) at valid
  simp only [digit,Formula.safe,Formula.tree,ResidueVerdict.next,Term.minus,Term.plus,Term.eval,Bin.eval,
    Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]
  split <;> (try split) <;> (try split) <;> first | trivial | (change _<B;omega)

end Paper7.CircuitLanguages.Preparation.ResidueInner
#print axioms Paper7.CircuitLanguages.Preparation.ResidueInner.pair_digit
