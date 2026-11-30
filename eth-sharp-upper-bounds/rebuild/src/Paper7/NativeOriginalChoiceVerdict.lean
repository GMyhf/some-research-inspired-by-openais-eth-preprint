import Paper7.NativeChoiceVerdict
import Paper7.NativeChoiceDenseAddress

/-! The real verdict accepts exactly one original legal row-choice
vector with the specified dependent exponent; invalid rectangular labels
and unused high-bit encodings cannot contribute accepting paths. -/
namespace Paper7.NativeChoiceVerdict
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeChoiceFrequency WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages.Preparation

theorem choice_bound {B groups d K:ℕ} {s:Symbols B groups} {p:Fin B} {g:Fin groups}
    (pick:Option (Target s p g d K)):NativeChosenRow.choiceCode pick≤2^(d+1)*K:=by
  cases pick with
  | none=>exact Nat.zero_le _
  | some u=>
    have small:=rectangle_bound (2^(d+1)) K u.1.val u.2
    change 1+u.1.val.val*K+u.2.val≤2^(d+1)*K
    omega

theorem original {M B groups d K:ℕ} {s:Symbols B groups} (β:Address s d K) (p:Fin B) (g:Fin groups)
    (choiceWidth fields H exponents acc:ℕ) (m:ℤ→Bool) (codes:Fin M→ℕ)
    (fieldfit:fields+(choiceWidth+1)*M≤acc) (expfit:exponents+H*(2^(d+1)*K)≤acc)
    (width:2^(d+1)*K+1≤2^(choiceWidth+1))
    (codeBounds:∀i,codes i<2^(choiceWidth+1))
    (exponentBounds:∀(r:Tile d) (k:Fin K),NativeOriginalSourceFactors.dense β p g r k<2^H)
    (codeFields:∀i:Fin M,view m (fields+(choiceWidth+1)*i.val) (choiceWidth+1)=
      (BitStream.low (choiceWidth+1) (codes i) []).reverse)
    (expFields:∀(r:Tile d) (k:Fin K),view m (exponents+H*(r.val*K+k.val)) H=
      (BitStream.low H (NativeOriginalSourceFactors.dense β p g r k) []).reverse):
    let v:Fin 7→ℕ:=![choiceWidth,2^(d+1)*K,M,fields,H,exponents,acc]
    let out:=rows 0 m (family.rows v)
    (∀j:ℕ,j<acc → out j=m j) ∧
      (out acc=true ↔ ∃!pick:Fin M→Option (Target s p g d K),
        (∀i,NativeChosenRow.choiceCode (pick i)=codes i) ∧ ModeChoices.degreeOf pick=β p g):=by
  classical
  have bounds:∀j,j<2^(d+1)*K → denseFlat β p g j<2^H:=by
    intro j hj
    rw [denseFlat,dif_pos hj]
    exact exponentBounds _ _
  have inputs:∀j,j<2^(d+1)*K → view m (exponents+H*j) H=(BitStream.low H (denseFlat β p g j) []).reverse:=by
    intro j hj
    obtain ⟨r,k,rfl⟩:=flat_codes (2^(d+1)) K j hj
    rw [flat_at]
    exact expFields r k
  have done_:=computed choiceWidth (2^(d+1)*K) M fields H exponents acc m codes (denseFlat β p g)
    fieldfit expfit width codeBounds bounds codeFields inputs
  refine ⟨done_.1,?_⟩
  rw [done_.2,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,flat_iff]
  constructor
  · rintro ⟨bounded,counts⟩
    exact accepted_decode β p g codes bounded counts
  · rintro ⟨pick,⟨encoded,degree⟩,_⟩
    have source:NativeChosenRow.choiceCode∘pick=codes:=funext encoded
    refine ⟨fun i=>by rw [←encoded i];exact choice_bound (pick i),?_⟩
    rw [←source]
    exact (degree_iff β p g pick).mp degree

theorem read_original {M B groups d K:ℕ} {s:Symbols B groups} (β:Address s d K) (p:Fin B) (g:Fin groups)
    (choiceWidth fields H exponents acc:ℕ) (m:ℤ→Bool)
    (fieldfit:fields+(choiceWidth+1)*M≤acc) (expfit:exponents+H*(2^(d+1)*K)≤acc)
    (width:2^(d+1)*K+1≤2^(choiceWidth+1))
    (exponentBounds:∀(r:Tile d) (k:Fin K),NativeOriginalSourceFactors.dense β p g r k<2^H)
    (expFields:∀(r:Tile d) (k:Fin K),view m (exponents+H*(r.val*K+k.val)) H=
      (BitStream.low H (NativeOriginalSourceFactors.dense β p g r k) []).reverse):
    let v:Fin 7→ℕ:=![choiceWidth,2^(d+1)*K,M,fields,H,exponents,acc]
    let out:=rows 0 m (family.rows v)
    (∀j:ℕ,j<acc → out j=m j) ∧
      (out acc=true ↔ ∃!pick:Fin M→Option (Target s p g d K),
        (∀i,NativeChosenRow.choiceCode (pick i)=ResidueSlices.number m
          (fields+(choiceWidth+1)*i.val) (choiceWidth+1)) ∧ ModeChoices.degreeOf pick=β p g):=
  original β p g choiceWidth fields H exponents acc m
    (fun i=>ResidueSlices.number m (fields+(choiceWidth+1)*i.val) (choiceWidth+1))
    fieldfit expfit width (fun _=>FiniteThreshold.number_lt _) exponentBounds
    (fun _=>NativeBinaryFieldNumber.canonical ..) expFields

#print axioms choice_bound
#print axioms original
#print axioms read_original
end Paper7.NativeChoiceVerdict
