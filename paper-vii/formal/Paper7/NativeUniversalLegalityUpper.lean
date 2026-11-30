import Paper7.NativeUniversalLegalityCertificates
import Paper7.NativeUniversalLegalityTrace
import Paper7.GenericNativePaid
import Paper7.NativeDfsLeafMaskFile
import Paper7.CircuitLanguageShortWitness

/-! The general full-box or public-promise verifier follows the actual finite
gate list. Its source hypotheses are a polynomial-time startupr and clone of
one metered gate step (dispatch, operand fetch, actual applicability test and
update). The complete verifier is built by bounded physical iteration. -/
noncomputable section
namespace Paper7.NativeRecognition
open NativeDfsControl NativeDfsControl.Files NormalBarrier
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure BoxFamily where
  Problem : Type
  Operation : Type
  State : Type
  file : Problem→Word
  vars : Problem→ℕ
  program : Problem→List Operation
  step : Operation→State→Option State
  initial : (a : Problem)→(Fin (vars a)→Bool)→State
  promise : (a : Problem)→(Fin (vars a)→Bool)→Bool

def BoxFamily.good (P : BoxFamily) (a : P.Problem) :=
  onBox P.step (P.program a) (P.initial a) (P.promise a)

def BoxFamily.bits (P : BoxFamily) (c d : ℕ)
    (fits : ∀a,P.vars a≤c*((P.file a).length+1)^d) (v : Witness P.file c d) :
    Fin (P.vars v.1)→Bool := fun i=>v.2 (Fin.castLE (fits _) i)

def BoxFamily.rounds (P : BoxFamily) {c d : ℕ} (v : Witness P.file c d) :=
  (P.program v.1).length+1

def BoxFamily.log (P : BoxFamily) (c d : ℕ)
    (fits : ∀a,P.vars a≤c*((P.file a).length+1)^d) (v : Witness P.file c d) (j : ℕ) :=
  scan P.step (P.program v.1) (P.initial v.1 (P.bits c d fits v)) j

def BoxFamily.flag (P : BoxFamily) (c d : ℕ)
    (fits : ∀a,P.vars a≤c*((P.file a).length+1)^d) (v : Witness P.file c d) (j : ℕ) :=
  P.promise v.1 (P.bits c d fits v) && failed (P.log c d fits v j)

def BoxFamily.store (P : BoxFamily) (c d : ℕ)
    (fits : ∀a,P.vars a≤c*((P.file a).length+1)^d)
    (payload : Witness P.file c d→ℕ→Checked P.State→Word)
    (v : Witness P.file c d) (j : ℕ) : Word :=
  P.flag c d fits v j::payload v j (P.log c d fits v j)

theorem final_scan {O S : Type} (step : O→S→Option S) (g : List O) (s : S) :
    scan step g s (g.length+1)=scan step g s g.length := by
  rw [scan,List.getElem?_eq_none le_rfl]
  cases scan step g s g.length <;> rfl

/-- The state contains the unread records, live storage, public promise flag
and the tagged first-failure index. A class declares the concrete encoding
of these fields and supplies the ordinary one-record transition on it. -/
theorem BoxFamily.upper (P : BoxFamily) (c d : ℕ)
    (fits : ∀a,P.vars a≤c*((P.file a).length+1)^d)
    (payload : Witness P.file c d→ℕ→Checked P.State→Word)
    (A e B k : ℕ)
    (n : ∀v : Witness P.file c d,P.rounds v≤A*((witnessFile P.file v).length+1)^e)
    (storage : ∀v j,j≤P.rounds v→(P.store c d fits payload v j).length≤B*((witnessFile P.file v).length+1)^k)
    (startup : Prints (witnessFile P.file) (fun v=>P.store c d fits payload v 0))
    (instruction : Prints (TraceClock.from_ P.rounds (P.store c d fits payload))
      (TraceClock.into P.rounds (P.store c d fits payload))) :
    Upper P.file P.good := by
  classical
  let R := @BoxFamily.rounds P c d
  let BState := P.store c d fits payload
  let test := fun v=>P.flag c d fits v (R v)
  have finish : Prints (fun v=>BState v (R v)) (fun v=>[test v]) :=
    NativeDfsLeaf.MaskFile.takeBit test (fun v=>payload v (R v) (P.log c d fits v (R v)))
  have run_ := TraceClock.repeated (witnessFile P.file) (fun v=>[test v]) R (fun _=>1)
    BState (fun _=>Nat.zero_lt_succ _) (fun _=>Nat.zero_lt_one) B k storage startup finish (TraceClock.ordinary instruction)
  have timed : TraceClock.Runs (witnessFile P.file) (fun v=>[test v]) R := by simpa only [Nat.mul_one] using run_
  have verifier := GenericNative.polynomial_factor timed A e n
  apply certificates c d test verifier
  intro a
  constructor
  · intro bad
    obtain ⟨x,i,inside,lt,first⟩ := (box_counterexample ..).mp bad
    let y := NativeBoolean.BinaryCode.padded (P.vars a) (c*((P.file a).length+1)^d) x
    have eq : P.bits c d fits ⟨a,y⟩=x :=
      NativeBoolean.BinaryCode.restricted_padded (fits a) x
    have hit := (failed_iff ..).mpr ⟨i,lt,first⟩
    refine ⟨y,?_⟩
    change (P.promise a (P.bits c d fits ⟨a,y⟩) && failed (scan P.step (P.program a)
      (P.initial a (P.bits c d fits ⟨a,y⟩)) ((P.program a).length+1)))=true
    rw [eq,final_scan,inside,hit];rfl
  · rintro ⟨y,h⟩ legal
    let x := P.bits c d fits ⟨a,y⟩
    change (P.promise a x && failed (scan P.step (P.program a) (P.initial a x) ((P.program a).length+1)))=true at h
    rw [final_scan,Bool.and_eq_true] at h
    exact Bool.noConfusion ((legal x h.1).symm.trans h.2)

end Paper7.NativeRecognition
