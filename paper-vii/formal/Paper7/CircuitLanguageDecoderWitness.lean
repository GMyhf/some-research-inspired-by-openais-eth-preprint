import Paper7.CircuitLanguageDecoderFields

/-! Produce the original verifier's own paired input. The active
description can decode to any binary string. The certificate prefix
is selected by the decoded length and the original witness clock. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def lead (w : Word) := Fields.unary w.length++w
def nested (a q y : Word) := Tagged.pairWord a (Tagged.pairWord q y)
def result (c p : ℕ) (a y : Word) := Tagged.pairWord a (WitnessSlice.digits y (c*(a.length+1)^p))
def clip (c p : ℕ) := (((Piece.ofCode (FieldsPass.code true)).thenDo (.ofCode (FieldsPass.code false))).thenDo
  (.arith (WitnessLength.lengthCode c p))).thenDo (.ofCode WitnessSlice.code)
def clipFee (c p a q : ℕ) := (2*a+2)+1+(2*q+2)+1+WitnessLength.time 0 a c p+1+c*(a+1)^p

theorem clipped (a q y : Word) (c p : ℕ) (A : Word→Bool) :
    ∃d : Data 10,Runs (clip c p) (Fields.word (nested a q y)) A Data.empty d (clipFee c p a.length q.length) ∧
      d.word=result c p a y := by
  let x:=Fields.word (nested a q y)
  let l:=lead a
  let z:=l++lead q
  let s:=WitnessLength.clean 0 0 0 a.length 0 l
  have outer:=FieldsPass.passed true [] a (Tagged.pairWord q y) [] 0 A
  have first : Runs (.ofCode (FieldsPass.code true)) x A Data.empty ⟨l.length,s.reg,l⟩ (2*a.length+2) := by
    simpa [x,nested,l,s,lead,Tagged.pairWord,List.append_assoc,Data.empty,FieldsPass.plus,FieldsPass.copied,WitnessLength.clean] using outer
  have inner:=FieldsPass.passed false l q y l a.length A
  have second : Runs (.ofCode (FieldsPass.code false)) x A ⟨l.length,s.reg,l⟩ ⟨z.length,s.reg,l⟩ (2*q.length+2) := by
    simpa only [x,nested,z,l,s,lead,FieldsPass.plus,FieldsPass.copied,Bool.false_eq_true,if_false,Nat.add_zero,List.append_nil,Tagged.pairWord,List.append_assoc] using inner
  obtain ⟨t,clock,prefix_,bits,_⟩:=WitnessLength.calculated 0 0 0 a.length c p l
  have timer:=run_arith x A (z.length:ℤ) clock
  have tail:=WitnessSlice.copied z y t.out t.reg A
  rw [show z++y=nested a q y by simp only [z,l,lead,nested,Tagged.pairWord,List.append_assoc]] at tail
  have all:=run_join (run_join (run_join first second) timer) tail
  rw [bits] at all
  refine ⟨_,all,?_⟩
  change t.out++WitnessSlice.digits y (c*(a.length+1)^p)=_
  rw [prefix_]
  simp only [l,lead,result,Tagged.pairWord,List.append_assoc]

theorem clip_real (a q y : Word) (c p : ℕ) :
    At (warm (clip c p)) (port 10) (Fields.word (nested a q y)) (Fields.word (result c p a y))
      (clipFee c p a.length q.length+(result c p a y).length+4) := by
  obtain ⟨s,path,bytes⟩:=clipped a q y c p (fun _=>false)
  obtain ⟨t,le,ok,atZero,file⟩:=warmed path
  rw [bytes] at le file
  exact ⟨t,le,ok,atZero,file⟩

theorem result_length (c p : ℕ) (a y : Word) : (result c p a y).length=2*a.length+1+c*(a.length+1)^p := by
  simp [result,Tagged.pairWord,Fields.unary,WitnessSlice.digits];omega

end Paper7.CircuitLanguages.Preparation.Decoder
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.clip_real
