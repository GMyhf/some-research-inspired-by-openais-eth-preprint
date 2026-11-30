import Paper7.CircuitLanguageShortDecoder
import Paper7.CircuitLanguageWitnessLength
import Paper7.CircuitLanguageWitnessSlice

/-! From the original paired input, print the actual original verifier's
pair with its exact witness length, preceded by one validity flag.
The decoded header is read before any candidate witness cell. -/
namespace Paper7.CircuitLanguages.Preparation.UnaryPreparation
open Relativized Counter Control ShortHeader

def flag : Piece 10 := .ofCode (single (fun sn => ⟨.stay,fun _=>.stay,some (sn.zero 3)⟩))
def program (k c p : ℕ) := ((((ShortDecoder.program k).thenDo flag).thenDo (.arith WitnessLength.first)).thenDo
  (.arith (WitnessLength.lengthCode c p))).thenDo (.ofCode WitnessSlice.code)

def number (k : ℕ) (q : Word) := (ShortDecoder.outcome k q).value
def good (k : ℕ) (q : Word) := decide ((ShortDecoder.outcome k q).errors=0)
def count (c p n : ℕ) := c*(n+1)^p
def tagged (k c p : ℕ) (q y : Word) := let n := number k q
  good k q::Tagged.pairWord (Unary.source n) (WitnessSlice.digits y (count c p n))

def time (k c p : ℕ) (q : Word) := let n := number k q
  ShortDecoder.time k q+1+1+1+(20*n+7)+1+WitnessLength.time (padPart q).n n c p+1+count c p n

theorem fixed (k : ℕ) (q : Word) : (ShortDecoder.final k q).regs=
    (WitnessLength.clean (padPart q).n (ShortDecoder.outcome k q).errors (ShortDecoder.outcome k q).credit
      (number k q) 0 []).reg := by
  funext i
  fin_cases i <;> simp +decide [ShortDecoder.final,ShortDecoder.base,Bounded.dataAt,Bounded.tape,Bounded.frame,number,
    WitnessLength.clean,shape,WordSimulation.MultiTape.CounterCode.Stmt.Store.set,WordSimulation.MultiTape.CounterCode.update]

theorem compute (k c p : ℕ) (q y : Word) (A : Word→Bool) :
    ∃d : Data 10,Runs (program k c p) (Fields.word (Tagged.pairWord q y)) A Data.empty d (time k c p q) ∧ d.word=tagged k c p q y := by
  let x := Fields.word (Tagged.pairWord q y)
  let l := Fields.unary q.length++q
  let n := number k q
  let d := (padPart q).n
  let u := ShortDecoder.outcome k q
  let b := good k q
  let s := ShortDecoder.final k q
  let out := [b]++WitnessLength.pairHead n
  have pos : l.length=2*q.length+1 := by simp [l,Fields.unary];omega
  have src : x=Fields.word (l++y) := by simp [x,l,Tagged.pairWord,List.append_assoc]
  have start : s=⟨l.length,(WitnessLength.clean d u.errors u.credit n 0 []).reg,[]⟩ := by
    rw [pos]
    change (⟨2*q.length+1,s.regs,[]⟩:Data 10)=_
    rw [show s.regs=_ from fixed k q]
    simp [d,u,n]
  have markRun : Runs flag x A s ⟨l.length,(WitnessLength.clean d u.errors u.credit n 0 [b]).reg,[b]⟩ 1 := by
    obtain h := actual (fun sn : Snap 10 => ⟨.stay,fun _=>.stay,some (sn.zero 3)⟩) x A s
    rw [start] at h ⊢
    simpa [flag,effect,snapshot,Data.atPC,Move.nat,Move.int,Move.code,WordSimulation.MultiTape.displacement,
      WitnessLength.clean,good,b,u] using h
  have headRun := run_arith x A (l.length:ℤ) (WitnessLength.prefixed d u.errors u.credit n [b])
  obtain ⟨t,run,len,work,err⟩ := WitnessLength.calculated d u.errors u.credit n c p out
  have costRun := run_arith x A (l.length:ℤ) run
  have tailRun := WitnessSlice.copied l y out t.reg A
  rw [←src,←len] at tailRun
  have path := run_join (run_join (run_join (run_join (ShortDecoder.read k q y A) markRun) headRun) costRun) tailRun
  refine ⟨WitnessSlice.fill l y t.out t.reg (t.reg 1),?_,?_⟩
  · apply run_more path
    simp [time,count,n,work,d]
  change t.out++WitnessSlice.digits y (t.reg 1)=_
  rw [len,work]
  simp [tagged,count,out,b,n,WitnessLength.pairHead,Tagged.pairWord,Unary.source,List.append_assoc]

theorem valid (k : ℕ) (q : Word) : good k q=true ↔ ShortSyntax.valid k q := by
  have regs := (ShortDecoder.registers k q).1
  simpa [good,ShortDecoder.final,Bounded.dataAt,Bounded.tape,Bounded.frame] using regs

theorem uncapped (k : ℕ) (q : Word) (ok : ShortSyntax.valid k q) : number k q=ShortSyntax.numerical q := by
  have size := (ShortDecoder.registers k q).2
  exact size.trans (Nat.min_eq_left ok.2.2.2)

end Paper7.CircuitLanguages.Preparation.UnaryPreparation
#print axioms Paper7.CircuitLanguages.Preparation.UnaryPreparation.compute
