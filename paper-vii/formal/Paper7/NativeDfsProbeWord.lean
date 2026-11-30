import Paper7.NativeDfsProbeCoordinates
import Paper7.CircuitLanguageResidueSlices
import Paper7.AlgebraPermissionWordOutputs
import Paper7.NativeBinaryBitwise

/-! Expand a binary residue index into its complete U,V coefficient
array. Even a zero coordinate occupies its whole physical word. -/
namespace Paper7.NativeDfsProbe
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter BooleanTree
open CircuitLanguages.Preparation PermissionJetRingRegisters PermissionJetProductCell
open scoped Polynomial

def indexedDigit (e src q:Term k):Formula (k+1):=
  .branch ((q.up.plus (.constant 1)).minus e.up) (.constant 0)
    (.branch (ResidueSlices.index k) (.constant 0) (.bit (src.up.plus q.up)) (.fixed false)) (.fixed false)
def block (w e src q d:Term k):Family k:=ResidueSlices.paint w d (indexedDigit e src q)
def flat (w e number q:ℕ):Word w:=if q<e ∧ number.testBit q=true then 1 else 0

theorem digit_safe (e src q:Term k) (v:Fin k→ℕ) (i d:ℕ) (srcFit:src.eval v+e.eval v≤d):
    (indexedDigit e src q).safe (extend v i) d:=by
  simp only [indexedDigit,Formula.safe,Formula.tree,Term.minus,Term.plus,Term.eval,Bin.eval,Term.lifted,
    ResidueSlices.index,extend,Fin.lastCases_last]
  split
  · split
    · change src.eval v+q.eval v<d;omega
    · trivial
  · trivial

theorem word_value (w e src q d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (number:ℕ)
    (fit:src.eval v+e.eval v≤d.eval v) (raw:view m (src.eval v) (e.eval v)=BitStream.low (e.eval v) number []):
    let out:=rows 0 m ((block w e src q d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧ view out (d.eval v) (w.eval v)=encode (w.eval v) (flat (w.eval v) (e.eval v) number (q.eval v)):=by
  obtain ⟨bits,old⟩:=ResidueSlices.painted w d (indexedDigit e src q) v m (fun i _=>digit_safe e src q v i _ fit)
  refine ⟨old,?_⟩
  let Q:=q.eval v;let E:=e.eval v;let W:=w.eval v
  have law (i:Fin W): (indexedDigit e src q).value (extend v i.val) m=
      decide (Q<E ∧ i.val=0 ∧ number.testBit Q=true):=by
    simp only [indexedDigit,UniformTableau.branch_value,Term.minus,Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,
      extend,Fin.lastCases_last]
    by_cases lt:Q<E
    · have z:q.eval v+1-e.eval v=0:=by omega
      rw [if_pos z];by_cases low:i.val=0
      · rw [if_pos low,UniformTableau.bit_value]
        have read_:m (src.eval v+Q:ℕ)=number.testBit Q:=(low_at ..).mp raw ⟨Q,lt⟩
        simp only [Term.eval,Bin.eval,Term.lifted,lt,low,true_and]
        change m (src.eval v+Q:ℕ)=decide (number.testBit Q=true)
        rw [read_];cases number.testBit Q <;>rfl
      · rw [if_neg low];simp [low];rfl
    · have nz:q.eval v+1-e.eval v≠0:=by omega
      rw [if_neg nz];simp [lt];rfl
  by_cases both:Q<E ∧ number.testBit Q=true
  · change view _ _ W=encode W (if Q<E ∧ number.testBit Q=true then 1 else 0)
    rw [if_pos both,show (1:Word W)=(1:ℕ) by simp,encode_cast]
    apply (low_at ..).mpr;intro i;apply (bits i).trans ((law i).trans ?_)
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq];tauto
  · change view _ _ W=encode W (if Q<E ∧ number.testBit Q=true then 1 else 0)
    rw [if_neg both,show (0:Word W)=(0:ℕ) by simp,encode_cast]
    apply (low_at ..).mpr;intro i;apply (bits i).trans ((law i).trans ?_)
    rw [Nat.zero_testBit];apply decide_eq_false;tauto
end Paper7.NativeDfsProbe
#print axioms Paper7.NativeDfsProbe.word_value
