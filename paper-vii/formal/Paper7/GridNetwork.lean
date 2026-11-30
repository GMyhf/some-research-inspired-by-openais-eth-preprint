import Paper7.GridInterpolation
import Paper7.PortExpansion

namespace Paper7.GridNetwork

open MvPolynomial PortPolynomial
open scoped BigOperators Classical

variable {E R : Type} [Fintype E] [DecidableEq E] [CommRing R] {k : ℕ}

noncomputable def readout (node : Fin k → R) (P : MvPolynomial E R) : R :=
  coeff (BoxTop.exponent (k-1)) (GridInterpolation.remainder node P)

theorem readout_sum {J : Type*} (node : Fin k → R) (s : Finset J) (P : J → MvPolynomial E R) :
    readout node (∑ j∈s,P j)=∑ j∈s,readout node (P j) := by
  simp only [readout,GridInterpolation.remainder,GridInterpolation.top,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem readout_C (node : Fin k → R) (a : R) (P : MvPolynomial E R) :
    readout node (C a*P)=a*readout node P := by
  simp only [readout,GridInterpolation.remainder,GridInterpolation.top,map_mul,eval_C,mul_assoc]
  exact (Finset.mul_sum _ _ _).symm

variable {V W : Type} [Fintype V] [Fintype W]

noncomputable def polynomial (node : Fin k → R) (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R) : MvPolynomial E R :=
  PortExpansion.side left (fun v b => C (A v b))
      (fun e b => UnivariatePort.embed e (GridDualPair.left b))*
    PortExpansion.side right (fun w b => C (B w b))
      (fun e b => UnivariatePort.embed e (GridDualPair.right (GridInterpolation.vanishing node) b))

theorem expansion (node : Fin k → R) (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R) :
    polynomial node left right A B=
      ∑ x : E → Bool,∑ y : E → Bool,
        C ((∏ v,A v (fun e => x e.val))*(∏ w,B w (fun e => y e.val)))*
          UnivariatePort.tensor (fun e => GridDualPair.left (x e)*
            GridDualPair.right (GridInterpolation.vanishing node) (y e)) := by
  rw [polynomial,PortExpansion.both_expand]
  simp only [map_mul,map_prod,UnivariatePort.tensor]
  apply Finset.sum_congr
  · ext x; simp
  · intro x _
    apply Finset.sum_congr
    · ext y; simp
    · intro y _; rfl

theorem contraction [Nontrivial R] (node : Fin k → R) (h : NativeProbes.Separated node)
    (hk : 2≤k) (left : E → V) (right : E → W)
    (A : ∀ v,(Port left v → Bool) → R) (B : ∀ w,(Port right w → Bool) → R) :
    readout node (polynomial node left right A B)=
      ∑ x : E → Bool,(∏ v,A v (fun e => x e.val))*(∏ w,B w (fun e => x e.val)) := by
  rw [expansion,readout_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [readout_sum]
  simp_rw [readout_C]
  have pair (a b : Bool) : GridDualPair.read (GridInterpolation.vanishing node)
      (GridDualPair.left a*GridDualPair.right (GridInterpolation.vanishing node) b)=
      if a=b then 1 else 0 :=
    GridDualPair.pairing _ (GridInterpolation.monic node)
      (by simpa only [GridInterpolation.vanishing_degree] using hk) a b
  have evalPair (y : E → Bool) : readout node (UnivariatePort.tensor
      (fun e => GridDualPair.left (x e)*GridDualPair.right (GridInterpolation.vanishing node) (y e)))=
      if x=y then 1 else 0 := by
    rw [readout,GridInterpolation.tensor_read node h (by omega)]
    simp only [pair]
    by_cases he : x=y
    · subst y; simp
    · rw [if_neg he]
      obtain ⟨e,he'⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he')
  simp only [evalPair]
  simp

#print axioms expansion
#print axioms contraction

end Paper7.GridNetwork
