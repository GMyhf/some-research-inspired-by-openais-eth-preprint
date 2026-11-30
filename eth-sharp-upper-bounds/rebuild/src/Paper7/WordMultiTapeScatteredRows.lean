import Paper7.WordMultiTapeScatteredSeed
import Paper7.CircuitLanguageResidueReadback
import Paper7.CircuitLanguageResidueSlices

/-! A fixed row family simulates the actual raw machine on gathered
input lanes, then returns its true output bit to a preserved prefix. -/
namespace Paper7.WordSimulation.MultiTape.ScatteredInput
open BooleanTree CounterCode.Stmt.Emitter UniformTableau Interpreter Flat
open CircuitLanguages.Preparation ResidueVerdict

def program (M : Machine q k B) (control : Fin q→Bool)
    (fields : Fin k→Fin B→Option (Field (Term d))) (n T : Term d):=
  GeneralTableau.program M n (.constant 0) T (registers control) (cells fields T)

def resultCell (q : ℕ) (n T : Term d) (tape : Fin k) (track : Fin B):=
  laneTerm q (baseTerm q k B n T (window (.constant 0) T)) (window (.constant 0) T) (.inr (tape,track)) T

theorem bit (M : Machine q k B) (control : Fin q→Bool)
    (fields : Fin k→Fin B→Option (Field (Term d))) (n T : Term d) (v : Fin d→ℕ)
    (bounded : ∀i h f,fields i h=some f→(f.values v).valid (n.eval v))
    (raw m : ℤ→Bool) (inputs : agree (n.eval v) m raw) (tape : Fin k) (track : Fin B) :
    rows 0 m ((program M control fields n T).rows v) ((resultCell q n T tape track).eval v)=
      (MultiTape.run M (state control (evaluated fields v) raw) (T.eval v)).tape tape 0 track:=by
  let bits : Fin (n.eval v)→Bool:=fun i=>raw i.val
  let S:=state control (evaluated fields v) raw
  let w:=(window (.constant 0) T).eval v
  have inWindow : T.eval v<w:=by
    change T.eval v<(window (.constant 0) T).eval v
    rw [window_value]
    change T.eval v<windowSize 0 (T.eval v)
    unfold windowSize
    omega
  let c : Col q k B w:=.inr (.inr (tape,track),⟨T.eval v,inWindow⟩)
  have init:=checked_input M control fields n T v bounded raw bits (fun _=>rfl)
  have h:=GeneralTableau.execute_config M n (.constant 0) T (registers control) (cells fields T) v
    S rfl bits init m (fun i=>inputs i.val i.isLt) c
  have address : (resultCell q n T tape track).eval v=
      loc (rowBase (n.eval v) (T.eval v) q k B w) w c:=by
    simp only [resultCell,laneTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,base_value]
    rfl
  rw [address]
  apply h.trans
  change (MultiTape.run M S (T.eval v)).tape tape (-(T.eval v:ℤ)+(T.eval v:ℤ)) track=_
  rw [neg_add_cancel]

def code (M : Machine q k B) (control : Fin q→Bool)
    (fields : Fin k→Fin B→Option (Field (Term d))) (n T b : Term d) (tape : Fin k) (track : Fin B) : Family d:=
  let base:=next b
  copyBack (.seq (ResidueSlices.paint n base (.bit (ResidueSlices.index d)))
    (ResiduePlacement.shift (program M control fields n T) base))
    (base.plus (resultCell q n T tape track)) b

theorem computed (M : Machine q k B) (control : Fin q→Bool)
    (fields : Fin k→Fin B→Option (Field (Term d))) (n T b : Term d) (v : Fin d→ℕ)
    (bounded : ∀i h f,fields i h=some f→(f.values v).valid (n.eval v))
    (raw : ℤ→Bool) (tape : Fin k) (track : Fin B) (fits : n.eval v≤b.eval v) :
    Works (n.eval v) (code M control fields n T b tape track) b v raw
      ((MultiTape.run M (state control (evaluated fields v) raw) (T.eval v)).tape tape 0 track):=by
  let base:=next b
  let f : Formula (d+1):=.bit (ResidueSlices.index d)
  let P:=program M control fields n T
  apply back
  intro m data
  let mid:=rows 0 m ((ResidueSlices.paint n base f).rows v)
  have safe (i : ℕ) (hi : i<n.eval v) : f.safe (extend v i) (base.eval v):=by
    change (ResidueSlices.index d).eval (extend v i)<base.eval v
    simp only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    change i<b.eval v+1
    omega
  obtain ⟨copied,kept⟩:=ResidueSlices.painted n base f v m safe
  have rawCopy : agree (n.eval v) (ResiduePlacement.suffix (base.eval v) mid) raw:=by
    intro i hi
    have h:=copied ⟨i,hi⟩
    simp only [f,bit_value,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] at h
    change mid ((base.eval v:ℤ)+(i:ℤ))=raw i
    rw [←Nat.cast_add]
    exact h.trans (data i hi)
  have shifted:=ResiduePlacement.computed P base v mid
  have answer:=bit M control fields n T v bounded raw (ResiduePlacement.suffix (base.eval v) mid) rawCopy tape track
  simp only [Family.rows,rows_append]
  constructor
  · exact (shifted.1 _).trans answer
  · intro i lo
    have lower : i<base.eval v:=by change i<b.eval v+1;omega
    exact (shifted.2 i lower).trans (kept i lower)

#print axioms computed
end Paper7.WordSimulation.MultiTape.ScatteredInput
