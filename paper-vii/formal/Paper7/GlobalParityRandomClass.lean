import Paper7.GlobalParityAddressSolver
import Paper7.GlobalParityClockedVerifier
import Paper7.GlobalParityRandomPadding

/-! The class corollary of GB6. RP uses a single globally polynomial
ordinary verifier, a fixed polynomial number of independent fair bits,
perfect soundness, and probability at least one half for every yes input.
The physical address solver need only agree with the actual native returns
on correctly written requests; it decides its language on the entire domain. -/
noncomputable section
namespace Paper7.GlobalParityRandomClass
open GlobalParityBareModulusData GlobalParityModulusMenu GlobalParityExactRandomReduction GlobalParityModulusCoins
open GlobalParityRandomPadding GlobalParityAddressSolver
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def RP (L:Language) : Prop := ∃V:Verifier,∃C d:ℕ,∀x:Input,
  (¬L x→∀r:Fin (C*(x.1+1)^d)→Bool,¬Accepts V.decider (ReductionLanguages.pair x r)) ∧
  (L x→2^(C*(x.1+1)^d)≤2*Fintype.card {r:Fin (C*(x.1+1)^d)→Bool//Accepts V.decider (ReductionLanguages.pair x r)})

theorem rp_np {L:Language} (h:RP L) : NP L := by
  obtain ⟨V,C,d,spec⟩:=h;refine ⟨V,C,d,?_⟩;intro x;constructor
  · intro yes
    let w:=C*(x.1+1)^d
    let T:Type:={r:Fin w→Bool//Accepts V.decider (ReductionLanguages.pair x r)}
    have many : 2^w≤2*Fintype.card T:=(spec x).2 yes
    have pos:0<(2:ℕ)^w:=pow_pos (by decide) _
    obtain ⟨r⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card T by omega)
    exact ⟨r.val,r.property⟩
  · rintro ⟨r,works⟩;by_contra no;exact (spec x).1 no r works

theorem half (V:Verifier) (c e:ℕ) (x:Input)
    (h:∃u:Fin (amount c e x)→Bool,Accepts V.decider (ReductionLanguages.pair x u)) :
    2^(totalCoins c e x) ≤ 2*Fintype.card {r:Fin (totalCoins c e x)→Bool//positive V (⟨x,r⟩:Tape c e)} := by
  let a:=totalCoins c e x
  let Y:=Fintype.card {r:Fin a→Bool//positive V (⟨x,r⟩:Tape c e)}
  have h1:(1/2:ℝ)<(Y:ℝ)/(2:ℝ)^a:=GlobalParitySelectedFour.greater_half.trans_le (probability V x h)
  have lt:=(lt_div_iff₀ (by positivity:(0:ℝ)<(2:ℝ)^a)).mp h1
  have enough:(2:ℝ)^a≤2*(Y:ℝ):=by linarith
  exact_mod_cast enough

theorem np_rp {B L:Language} (addr:AddressLanguage B) (fast:PolynomialDecision B) (h:NP L) : RP L := by
  obtain ⟨V,c,e,src⟩:=h
  have result:=GlobalParityAddressSolver.run_ addr fast V c e
  have selected : Exec (fun t:Pad c e=>bare (view t)) (fun t=>[decide (positive V (view t))]) := by
    obtain ⟨D,o,C,d,exec⟩:=result;exact ⟨D,o,C,d,fun t=>exec (view t)⟩
  have prep:=PermissionFixedPhysicalMap.compose (shortened c e) selected
  obtain ⟨W,exec⟩:=GlobalParityClockedVerifier.verifier prep
  have correct (t:Pad c e) : Accepts W.decider (ReductionLanguages.pair t.x t.raw) ↔ positive V (view t) := by
    rw [←file_pair t];exact (exec t).trans (by simp)
  refine ⟨W,A c,e*2,?_⟩;intro x;constructor
  · intro no r
    let t:Pad c e:=⟨x,r⟩
    exact mt (correct t).mp (one_sided V x (mt (src x).mpr no) (view t).raw)
  · intro yes
    let a:=totalCoins c e x;let b:=powSize c e x
    let p:=fun r:Fin a→Bool=>positive V (⟨x,r⟩:Tape c e)
    let good:=fun r:Fin b→Bool=>Accepts W.decider (ReductionLanguages.pair x r)
    have fit:a≤b:=fits c e x
    let equiv_ : {r:Fin b→Bool//good r} ≃ {r:Fin b→Bool//p ((split a b fit r).1)} :=
      Equiv.subtypeEquivRight (fun r=>correct (⟨x,r⟩:Pad c e))
    have count : Fintype.card {r:Fin b→Bool//good r}=Fintype.card {r:Fin a→Bool//p r}*2^(b-a) :=
      (Fintype.card_congr equiv_).trans (multiplicity fit p)
    have low:2^a≤2*Fintype.card {r:Fin a→Bool//p r}:=half V c e x ((src x).mp yes)
    change 2^b≤2*Fintype.card {r:Fin b→Bool//good r}
    rw [count,←Nat.mul_assoc]
    have power:(2:ℕ)^b=2^a*2^(b-a):=by rw [←pow_add];congr 1;omega
    rw [power];exact Nat.mul_le_mul_right _ low

theorem np_eq_rp {B:Language} (actual:AddressLanguage B) (poly:PolynomialDecision B) : NP=RP := by
  funext L;exact propext ⟨np_rp actual poly,rp_np⟩

#print axioms np_eq_rp
end Paper7.GlobalParityRandomClass
end
