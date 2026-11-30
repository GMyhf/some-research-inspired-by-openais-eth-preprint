import Paper7.CircuitLanguageResidueInnerPair
import Paper7.CircuitLanguageResidueVerifierRows
import Paper7.WordMultiTapeUniformTableau

/-! Render the complete original verifier on its genuine inner pair.
Both the guessed YES word and its fixed-width original certificate are
actually copied, then the accepting register is fetched at its own clock. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueInner
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Flat Interpreter
open ResidueVerdict

def powerClock (V : Verifier) (n : Term k):=
  (.constant V.coefficient : Term k).times (UniformTableau.Fixed.power (next n) V.degree)
theorem clock_value (V : Verifier) (n : Term k) (v : Fin k→ℕ) :
    (powerClock V n).eval v=V.coefficient*(n.eval v+1)^V.degree:=by
  simp only [powerClock,Term.times_value,UniformTableau.Fixed.power_value,next,Term.plus,Term.eval,Bin.eval]
def code (V : Verifier) (n w a c b : Term k):Family k:=
  let L:=length_ n w
  let T:=powerClock V L
  let B:=next b
  let inner:=ResidueSlices.paint L B (digit n.up a.up c.up (ResidueSlices.index k))
  let body:=ResiduePlacement.shift (UniformTableau.program V.decider.machine V.decider.control L T) B
  copyBack (.seq inner body) (B.plus (ResidueTableau.resultCell V.decider L T)) b
def answer (V : Verifier) (raw : ℤ→Bool) (n w a c : ℕ):Bool:=
  let y:=ResidueSlices.rawBits raw a n
  let z:=ResidueSlices.rawBits raw c w
  (run V.decider.machine (V.decider.initial (pair ⟨n,y⟩ z)) (V.time ⟨n,y⟩ w)).register V.decider.accept

theorem answer_iff (V : Verifier) (raw : ℤ→Bool) (n w a c : ℕ) :
    answer V raw n w a c=true ↔ Accepts V.decider (pair ⟨n,ResidueSlices.rawBits raw a n⟩ (ResidueSlices.rawBits raw c w)) :=
  (V.accepts ..).symm

theorem original (V : Verifier) (n w a c b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (N : ℕ)
    (left_ : a.eval v+n.eval v≤N) (right_ : c.eval v+w.eval v≤N) (fit : N≤b.eval v) :
    Works N (code V n w a c b) b v raw (answer V raw (n.eval v) (w.eval v) (a.eval v) (c.eval v)):=by
  let L:=length_ n w
  let T:=powerClock V L
  let B:=next b
  let f:=digit n.up a.up c.up (ResidueSlices.index k)
  let y:=ResidueSlices.rawBits raw (a.eval v) (n.eval v)
  let z:=ResidueSlices.rawBits raw (c.eval v) (w.eval v)
  let bits : Fin (L.eval v)→Bool:=(pair ⟨n.eval v,y⟩ z).2
  have fSafe (i : ℕ) (lo : i<L.eval v) : f.safe (extend v i) N:=by
    apply digit_safe n.up w.up a.up c.up (ResidueSlices.index k) _ _
    · simpa only [Term.lifted] using left_
    · simpa only [Term.lifted] using right_
    · simpa only [length_,next,Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]
        using (show i<(n.eval v+1)+(n.eval v+w.eval v) from lo)
  apply back;intro m data
  let A:=rows 0 m ((ResidueSlices.paint L B f).rows v)
  have room : N≤B.eval v:=fit.trans (Nat.le_add_right ..)
  obtain ⟨copied,previous⟩:=ResidueSlices.painted L B f v m (fun i lo=>(f.tree _).increase room (fSafe i lo))
  have genuine (i : Fin (L.eval v)) : A (B.eval v+i:ℕ)=bits i:=by
    apply (copied i).trans
    apply ((f.tree _).congr_mem m raw N (fSafe i i.isLt) data).trans
    have sample:=digit_value n.up a.up c.up (ResidueSlices.index k) (extend v i.val) raw
    simp only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] at sample
    exact sample.trans (pair_digit raw (n.eval v) (w.eval v) (a.eval v) (c.eval v) i).symm
  obtain ⟨evaluated,same⟩:=ResidueTableau.shifted V.decider B L T v A bits genuine
  simp only [Family.rows,rows_append]
  constructor
  · apply evaluated.trans
    have proper : T.eval v=V.time ⟨n.eval v,y⟩ (w.eval v):=clock_value V L v
    rw [proper];rfl
  · intro i low
    have src : i<B.eval v:=by change i<b.eval v+1;omega
    exact (same i src).trans (previous i src)
end Paper7.CircuitLanguages.Preparation.ResidueInner
#print axioms Paper7.CircuitLanguages.Preparation.ResidueInner.original
