import Paper7.CircuitLanguageCapClock
import Paper7.CircuitLanguageFieldWidth
import Paper7.CircuitLanguageShortSyntax

/-! A single finite-control program parses the original short unary
description embedded in the standard input/certificate pair. The
source head ends exactly at the candidate witness on success and
failure. The error register and the clipped decoded length are explicit. -/
namespace Paper7.CircuitLanguages.Preparation.ShortDecoder
open Relativized Counter ShortHeader UnaryFields Bounded

def err (q : Word) := WidthCheck.errors (payload q).length (widthPart q).n
  (missingCount (padPart q)+missingCount (widthPart q))
def cap (k : ℕ) (q : Word) := (padPart q).n^(k+1)
def base (q : Word) : Bounded.Tape := ⟨shape (padPart q).n 0 (payload q).length (err q),[]⟩
def outcome (k : ℕ) (q : Word) := CapClock.offset (err q) ((payload q).foldl Bounded.add (Bounded.start (cap k q)))
def final (k : ℕ) (q : Word) : Data 10 := Bounded.dataAt (base q) (2*q.length+1) 0 (outcome k q)

def program (k : ℕ) := ((ShortHeader.program.thenDo (.arith WidthCheck.check)).thenDo
   (.arith (CapClock.code (k+1)))).thenDo Bounded.reader

def time (k : ℕ) (q : Word) :=
  let d := (padPart q).n
  let b := (widthPart q).n
  let l := (payload q).length
  (q.length+d+b+5+1+(8*l+2*b+5)+1+CapClock.time d (k+1))+1+l*(9*cap k q+10)

theorem read (k : ℕ) (q y : Word) (A : Word→Bool) :
    Runs (program k) (Fields.word (Tagged.pairWord q y)) A Data.empty (final k q) (time k q) := by
  let x := Fields.word (Tagged.pairWord q y)
  let d := (padPart q).n
  let b := (widthPart q).n
  let l := (payload q).length
  let p := (beginning q).length
  let e := missingCount (padPart q)+missingCount (widthPart q)
  let s := base q
  have headerRun := ShortHeader.read q y A
  obtain ⟨v,vb,widthRun⟩ := WidthCheck.aligned [] d l b e
  have align_ : Runs (.arith WidthCheck.check) x A (result q) ⟨p,s.reg,s.out⟩ (8*l+2*b+5) :=
    run_more (run_arith x A (p:ℤ) widthRun) vb
  let initialAcc : Acc := ⟨0,cap k q,err q⟩
  have growthRun : Runs (.arith (CapClock.code (k+1))) x A ⟨p,s.reg,s.out⟩ (Bounded.dataAt s p l initialAcc) (CapClock.time d (k+1)) :=
    run_arith x A (p:ℤ) (CapClock.delivered [] d l (err q) (k+1))
  have boundWord := Bounded.traversed (beginning q) (payload q) y A s initialAcc (cap k q) (by simp [initialAcc])
  obtain ⟨v,vl,wordRun⟩ := boundWord
  have sourceEq : Fields.word (beginning q++(payload q++y))=x := congrArg Fields.word (raw_input q y)
  rw [sourceEq] at wordRun
  have lastPos : (beginning q).length+l=2*q.length+1 := by
    have h := congrArg List.length (raw_input q [])
    simp [Tagged.pairWord,Fields.unary] at h
    dsimp only [l]
    omega
  have value : (payload q).foldl Bounded.add initialAcc=outcome k q := by
    change (payload q).foldl Bounded.add (CapClock.offset (err q) (Bounded.start (cap k q)))=_
    exact CapClock.fold_offset ..
  rw [value,show (beginning q).length+(payload q).length=2*q.length+1 from lastPos] at wordRun
  have digits : Runs Bounded.reader x A (Bounded.dataAt s p l initialAcc) (final k q) (l*(9*cap k q+10)) := by
    refine ⟨Bounded.reader.code.first,v,vl,wordRun,?_⟩
    change (Control.looping Bounded.test Bounded.iteration.code).fetch (Control.top _) _=_
    rw [Control.head_op,if_neg]
    change ¬Control.guardAt Bounded.test x (Bounded.dataAt s _ 0 _)=true
    rw [Bounded.more];decide
  exact run_join (run_join (run_join headerRun align_) growthRun) digits

theorem registers (k : ℕ) (q : Word) :
    ((final k q).regs 3=0 ↔ ShortSyntax.valid k q) ∧
    (final k q).regs 5=min (ShortSyntax.numerical q) (cap k q) := by
  let u := (payload q).foldl Bounded.add (Bounded.start (cap k q))
  have ok : Bounded.represents (cap k q) (ShortSyntax.numerical q) u := Bounded.decoded .. 
  change ((err q+u.errors)=0 ↔ _) ∧ u.value=_
  refine ⟨?_,ok.1⟩
  rw [Nat.add_eq_zero_iff,ok.2.2]
  unfold err ShortSyntax.valid
  rw [WidthCheck.clean]
  cases a : (padPart q).tail <;> cases b : (widthPart q).tail <;> simp [missingCount,a,b,cap]

end Paper7.CircuitLanguages.Preparation.ShortDecoder
#print axioms Paper7.CircuitLanguages.Preparation.ShortDecoder.read
#print axioms Paper7.CircuitLanguages.Preparation.ShortDecoder.registers
