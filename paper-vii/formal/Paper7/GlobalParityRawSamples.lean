import Paper7.GlobalParityPowerDot
import Paper7.GlobalParityFourTrials
import Paper7.FiniteThreshold

/-! Uniform independent bit vectors are exactly uniform field points
and linear functionals. The actual chronological witness exponent is
its original most-significant-bit-first index. -/
noncomputable section
namespace Paper7.GlobalParityRawSamples
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerWords GlobalParityTowerPower
open QuadraticVerifier.RankReduction.Tape GlobalParityDualSampling
open scoped BigOperators
def basisElt (i:ℕ) (j:Fin (width i)):(tower i).K:=(tower i).coords.symm (Pi.single j 1)
def maskOf (i:ℕ) (f:Dual (tower i).K):Word i:=fun j=>f (basisElt i j)
theorem on_basis (i:ℕ) (b:Word i) (j:Fin (width i)):dual i b (basisElt i j)=b j:=by
  rw [sum_];simp [basisElt,Pi.single_apply]
theorem expand (i:ℕ) (x:(tower i).K):x=∑j:Fin (width i),(tower i).coords x j • basisElt i j:=by
  apply (tower i).coords.injective
  rw [map_sum];ext j
  simp [basisElt,Pi.single_apply]
theorem functional (i:ℕ) (f:Dual (tower i).K):dual i (maskOf i f)=f:=by
  ext x
  rw [sum_,show f x=∑j:Fin (width i),(tower i).coords x j*f (basisElt i j) from by
    conv_lhs=>rw [expand i x]
    rw [map_sum];simp]
  apply Finset.sum_congr rfl;intro j _;exact mul_comm ..
def dualEquiv (i:ℕ):Word i≃Dual (tower i).K:=
  ⟨dual i,maskOf i,fun b=>funext (on_basis i b),functional i⟩
def bitEquiv:F≃Bool:=⟨bit,fun x=>if x then 1 else 0,fun b=>by rcases GlobalParityCoordinates.bit b with h|h <;>rw [h] <;>decide,
  fun x=>by cases x <;>decide⟩
def rawWord (i:ℕ):Word i≃(Fin (width i)→Bool):=Equiv.arrowCongr (Equiv.refl _) bitEquiv
def sampleEquiv (i:ℕ):((Fin (width i)→Bool)×(Fin (width i)→Bool))≃GlobalParityFourTrials.Sample (tower i).K:=
  ((rawWord i).symm.trans (tower i).coords.toEquiv.symm).prodCongr ((rawWord i).symm.trans (dualEquiv i))
theorem append_one (w:List Bool) (b:Bool):exponent (w++[b])=exponent w+2^w.length*(if b then 1 else 0):=by
  induction w with
  | nil=>simp [exponent]
  | cons a w ih=>simp only [List.cons_append,exponent,ih,List.length_cons,pow_succ];ring
theorem spelling (x:Fin n→Bool):exponent (List.ofFn x).reverse=FiniteThreshold.number x:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.ofFn_succ,List.reverse_cons,append_one,List.length_reverse,List.length_ofFn,ih]
    cases h:x 0 <;>simp [FiniteThreshold.number,h,Nat.add_comm]
#print axioms sampleEquiv
#print axioms spelling
end Paper7.GlobalParityRawSamples
end
