import Paper7.CircuitLanguageUnaryRootEncoder
import Paper7.CircuitLanguageUnarySourceScan
import Paper7.CircuitLanguagePhysicalPreimage

/-! The complete ordinary source encoder returns the exact existing
short description on unary inputs and an invalid description on every
other source. Its construction, printing and output rewind all receive
one original-length polynomial clock for each fixed exponent. -/
namespace Paper7.CircuitLanguages.Preparation.UnaryPhysical
open Relativized Counter Control ReductionLanguages

def program (k : ℕ) := (Piece.ofCode UnaryScan.code).thenDo (choose (fun v=>v.zero 8) (RootMachine.branch k) (.write []))
def output (k : ℕ) (x : Input) : Word := if UnaryScan.clean x then Unary.encode k x.1 else []
def query (k : ℕ) (x : Input) := Fields.word (output k x)
def time (k n : ℕ) := n+1+(1+RootMachine.branchFee n k)
def rawFee (k n : ℕ) := time k n+((2*k+3)*n+4)+4

theorem run (k : ℕ) (x : Input) (A : Word→Bool) :
    ∃d : Data 13,Runs (program k) x A Data.empty d (time k x.1) ∧ d.word=output k x := by
  let s := UnaryScan.stage x x.1
  let guard_ := fun v : Snap 13=>v.zero 8
  obtain H := UnaryScan.counted x A
  by_cases valid : UnaryScan.clean x
  · obtain ⟨d,route,produced⟩ := RootMachine.exact x A k x.1
    have state : s=⟨x.1,(CountBank.bank x.1 0 x.1 (CountBank.empty [])).reg,[]⟩ := by
      change (⟨x.1,s.regs,[]⟩ : Data 13)=_
      rw [show s.regs=_ from UnaryScan.length x valid]
    rw [←state] at route
    have ok : guardAt guard_ x s=true := (UnaryScan.marked x).trans (decide_eq_true valid)
    refine ⟨d,run_join H (chosen_yes guard_ (RootMachine.branch k) (.write []) x A s d ok route),?_⟩
    exact produced.trans (show output k x=Unary.encode k x.1 from if_pos valid).symm
  · have ok : guardAt guard_ x s=false := (UnaryScan.marked x).trans (decide_eq_false valid)
    have raw := run_write [] x A s
    have path := run_join H (chosen_no guard_ (RootMachine.branch k) (.write []) x A s _ ok raw)
    refine ⟨_,run_more path ?_,by simp [s,UnaryScan.stage,output,valid]⟩
    dsimp only [time,RootMachine.branchFee,RootMachine.fieldFee]
    simp only [List.length_nil]
    omega

theorem short (k : ℕ) (x : Input) : (query k x).1≤(2*k+3)*Fields.root k x.1+4 := by
  change (output k x).length≤_
  unfold output;split
  · exact Unary.short .. 
  · simp

theorem printer (k : ℕ) : PrintsWithin (warm (program k)) (port 13) (query k) (rawFee k) := by
  apply compiled_print (program k) (query k) (time k) (fun n=>(2*k+3)*n+4)
  · intro x
    obtain ⟨d,path,eq⟩ := run k x (fun _=>false)
    exact ⟨d,path,by simpa only [query,Fields.bits_word] using eq⟩
  · intro x
    exact (short k x).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (RootMachine.at_most k x.1)) _)

theorem polynomial (k : ℕ) : PolyBound (rawFee k) := by
  unfold rawFee time RootMachine.branchFee RootMachine.fieldFee BinaryCounter.fee BinaryCounter.digitFee
  repeat' first | exact RootMachine.polynomial k | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

theorem correct (k : ℕ) (L : Language) (unaryL : ∀x,L x→Fields.bits x=Unary.source x.1) (x : Input) :
    Unary.language L k (query k x)↔L x := by
  have clean : UnaryScan.clean x↔Fields.bits x=Unary.source x.1 := by
    simpa [UnaryScan.clean,Fields.bits,Unary.source] using UnaryScan.unary (Fields.bits x)
  change (∃s,Unary.decode k (Fields.bits (query k x))=some s ∧ L (Fields.word s)) ↔ L x
  rw [show Fields.bits (query k x)=output k x from Fields.bits_word _]
  by_cases h : UnaryScan.clean x
  · have original : Fields.word (Unary.source x.1)=x := (congrArg Fields.word (clean.mp h).symm).trans (Fields.word_bits x)
    rw [show output k x=Unary.encode k x.1 from if_pos h,Unary.restores]
    simp [original]
  · have no : ¬L x := fun v=>h (clean.mpr (unaryL x v))
    rw [show output k x=[] from if_neg h,show Unary.decode k []=none from rfl]
    simp [no]

end Paper7.CircuitLanguages.Preparation.UnaryPhysical
#print axioms Paper7.CircuitLanguages.Preparation.UnaryPhysical.printer
#print axioms Paper7.CircuitLanguages.Preparation.UnaryPhysical.correct
