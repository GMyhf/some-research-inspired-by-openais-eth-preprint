import Paper7.CircuitLanguageExactWidthEquivalence
import Paper7.CircuitLanguageExactWidthNormalize
import Paper7.CircuitLanguageExactWidthEnvelope
import Paper7.CircuitLanguageExactWidthUnlist

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open ReductionLanguages WordSimulation.MultiTape

def RawCircuits:Prop:=
  ∃D : Decider,∃K d : ℕ,∃f : ℕ→ℕ,Sublinear f ∧ ∀(w : ℕ) (c : CircuitEncoding.Circuit (Fin w)),
    let x:=Fields.word (CircuitEncoding.Code.write c)
    Decision D x (∃y : Fin w→Bool,c.eval y=true) (K*(x.1+1)^d*2^(f w))

theorem listed_of_raw (H:RawCircuits):AllCircuits:=by
  obtain ⟨D,K,d,f,sub,solve⟩:=H
  let bound:=fun n : ℕ=>3*n+5+1+K*(n+1)^d
  have poly:PolyBound bound:=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    exact (((((PolyBound.constant 3).mul I).add (PolyBound.constant 5)).add one).add
      ((PolyBound.constant K).mul ((I.add one).pow d)))
  obtain ⟨C,e,fee⟩:=poly
  refine ⟨call ListedHeader.strip ListedHeader.stripped D,C,e,f,sub,?_⟩
  intro w c
  let x:=Fields.word (ExplicitFile.word c)
  let raw:=Fields.word (CircuitEncoding.Code.write c)
  have cost:raw.1≤x.1:=by change _≤(Fields.unary w++CircuitEncoding.Code.write c).length;rw [List.length_append];exact Nat.le_add_left _ _
  obtain ⟨t,ht,h⟩:=through (ListedHeader.tail_file w (CircuitEncoding.Code.write c)) (solve w c) Iff.rfl
  have before:3*x.1+5+1≤(3*x.1+5+1)*2^(f w):=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have runle:=Nat.mul_le_mul_right (2^(f w)) (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right cost 1) d))
  have total:=Nat.add_le_add before runle
  rw [←Nat.add_mul] at total
  exact ⟨t,ht.trans (total.trans (Nat.mul_le_mul_right _ (fee x.1))),h⟩

theorem raw_of_listed (H:AllCircuits):RawCircuits:=by
  obtain ⟨D,K,d,f,sub,solve⟩:=H
  obtain ⟨a,b,prep⟩:=OrdinaryFile.normalized
  let t:=fun n : ℕ=>a*(n+1)^b
  let g:=fun n : ℕ=>K*(t n+1)^d
  have poly:PolyBound (fun n=>t n+1+g n):=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    let T:=(PolyBound.constant a).mul ((I.add one).pow b)
    exact (T.add one).add ((PolyBound.constant K).mul ((T.add one).pow d))
  obtain ⟨C,e,limit⟩:=poly
  refine ⟨call OrdinaryFile.normalize OrdinaryFile.result D,C,e,ceiling_ f,smooth f sub,?_⟩
  intro w c
  let x:=Fields.word (CircuitEncoding.Code.write c)
  let y:=OrdinaryFile.listed c
  let u:=(OrdinaryFile.named c).length
  have fit:u≤w:=Relativized.CompactWords.dense_width (OrdinaryFile.embed c)
  obtain ⟨printed,len⟩:=prep c
  obtain ⟨τ,clock,done_⟩:=through printed (solve u (OrdinaryFile.compressed c)) (OrdinaryFile.decision c).symm
  have first:t x.1+1≤(t x.1+1)*2^(ceiling_ f w):=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have price:K*(y.1+1)^d≤g x.1:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) _)
  have expo:2^(f u)≤2^(ceiling_ f w):=Nat.pow_le_pow_right (by decide) (under f u w fit)
  have total:=Nat.add_le_add first (Nat.mul_le_mul price expo)
  rw [←Nat.add_mul] at total
  exact ⟨τ,clock.trans (total.trans (Nat.mul_le_mul_right _ (limit x.1))),done_⟩

theorem original_iff : RawCircuits ↔ AllRelations:=(Iff.intro listed_of_raw raw_of_listed).trans iff_

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.original_iff

