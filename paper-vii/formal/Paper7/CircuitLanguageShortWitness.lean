import Paper7.CircuitLanguageUnarySession
import Paper7.CircuitOracleRawWitness

/-! Relate actual tapes to the original variable-length and finite-tuple
interfaces. A longer short-language certificate is used only on the
permitted prefix, for both completeness and soundness. -/
namespace Paper7.CircuitLanguages.Preparation.ShortWitness
open Relativized Counter WordSimulation.MultiTape ReductionLanguages UnaryPreparation

theorem original_pair (x : Input) (y : Fin w→Bool) :
    Fields.bits (pair x y)=Tagged.pairWord (Fields.bits x) (List.ofFn y) := by
  have e := congrArg List.tail (RawWriter.pair_word x y)
  simpa [Fields.bits,Tagged.pairWord,raw,header,List.append_assoc] using e

theorem pair_data (x : Word) (y : Fin w→Bool) :
    Fields.word (Tagged.pairWord x (List.ofFn y))=pair (Fields.word x) y := by
  rw [←Fields.word_bits (pair (Fields.word x) y),original_pair,Fields.bits_word]

theorem sampled (w : Fin W→Bool) (extra : Word) (m : ℕ) (le : m≤W) :
    WitnessSlice.digits (List.ofFn w++extra) m=List.ofFn (fun j : Fin m=>w (Fin.castLE le j)) := by
  apply List.ext_getElem
  · simp [WitnessSlice.digits]
  · intro j left _
    have jm : j<m := by simpa [WitnessSlice.digits] using left
    have jW : j<(List.ofFn w).length := by simp;omega
    simp [WitnessSlice.digits,List.getElem?_append_left jW,List.getElem?_eq_getElem jW]

theorem actual (V : Verifier) (k c p : ℕ) (x : Input) (w : Fin W→Bool)
    (fit : count c p (number k (Fields.bits x))≤W) :
    let q := Fields.bits x
    let n := number k q
    let src := Fields.word (Unary.source n)
    Accepts (UnarySession.machine V k c p) (pair x w) ↔
      ShortSyntax.valid k q ∧ Accepts V.decider (pair src (fun j=>w (Fin.castLE fit j))) := by
  let q := Fields.bits x
  let y := List.ofFn w
  let pad := List.replicate ((Tagged.pairWord q y).length+1) false
  let M := UnarySession.machine V k c p
  have asPair : Normalizer.norm (Fields.bits (pair x w))=Tagged.pairWord q (y++pad) := by
    rw [original_pair];exact Normalizer.pair q y
  obtain ⟨t,_,stopped,answer⟩ := UnarySession.ordinary V k c p (pair x w) q (y++pad) asPair
  have same : Accepts M (pair x w) ↔ (run M.machine (M.initial (pair x w)) t).register M.accept=true := by
    constructor
    · rintro ⟨u,done,value⟩
      rw [terminal_equal M _ t u stopped done];exact value
    · exact fun h=>⟨t,stopped,h⟩
  apply same.trans
  apply answer.trans
  have prefix_ := sampled w pad (count c p (number k q)) fit
  change (ShortSyntax.valid k q ∧ Accepts V.decider (Fields.word
      (Tagged.pairWord _ (WitnessSlice.digits (y++pad) (count c p (number k q)))))) ↔ _
  rw [show WitnessSlice.digits (y++pad) (count c p (number k q))=_ from prefix_,pair_data]

theorem semantic (L : Language) (k : ℕ) (x : Input) :
    let q := Fields.bits x
    Unary.language L k x ↔ ShortSyntax.valid k q ∧ L (Fields.word (Unary.source (number k q))) := by
  constructor
  · rintro ⟨s,dec,member⟩
    obtain ⟨ok,eq⟩ := ShortSyntax.parsed.mp dec
    exact ⟨ok,by simpa [eq,uncapped _ _ ok] using member⟩
  · rintro ⟨ok,member⟩
    exact ⟨_,ShortSyntax.parsed.mpr ⟨ok,rfl⟩,by simpa only [uncapped _ _ ok] using member⟩

theorem padded {m W : ℕ} (fit : m≤W) (v : Fin m→Bool) :
    ∃w : Fin W→Bool,(fun j=>w (Fin.castLE fit j))=v := by
  refine ⟨fun i=>if h : i.val<m then v ⟨i.val,h⟩ else false,?_⟩
  funext j;simp

end Paper7.CircuitLanguages.Preparation.ShortWitness
#print axioms Paper7.CircuitLanguages.Preparation.ShortWitness.actual
#print axioms Paper7.CircuitLanguages.Preparation.ShortWitness.semantic
