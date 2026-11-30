import Paper7.MainMeasurements
import Paper7.MainMarkedOrigin
import Mathlib.Algebra.MvPolynomial.Rename

/-! Group factor evaluation with actual rational rows, unrestricted foreign
representatives and markers evaluated only on the owner group's present row. -/

namespace Paper7.MainGroups
open scoped BigOperators Polynomial
open Polynomial MainMeasurements MainScan

variable {V F R : Type} [Fintype V] [DecidableEq V] [Fintype F] [CommRing R] [Algebra ℚ R]
variable {I : F→Type}

structure Layout (V F : Type) where
  ng : ℕ
  size : Fin ng→ℕ
  coords : (Σ g,Fin (size g))≃V
  owner : F→Fin ng
  count : Fin ng→ℕ
  C : Coeff (fun g => Fin (size g)) count
  D : ℕ
  norm : RowNorm C D
  order : ∀g, Enumeration (Finset (Fin (size g)))

abbrev layoutBits (L : Layout V F) := Bits (fun g => Fin (L.size g))

noncomputable def whole (φ : (f:F)→MvPolynomial (I f) R) : MvPolynomial (Σ f,I f) R :=
  ∏ f, MvPolynomial.rename (Sigma.mk f) (φ f)

noncomputable def castRows (row : (Σ f,I f)→V→ℚ[X]) (i : Σ f,I f) (v : V) : R[X] :=
  (row i v).map (algebraMap ℚ R)

def mark (weight : V→Bool→R) (A : Finset V) := ∏ v, weight v (decide (v∈A))

noncomputable def argument (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ) (A B : Finset V) (i : Σ f,I f) : R[X] :=
  MainJets.evaluateAux B (MainJets.argument (castRows row i) (algebraMap ℚ R t) A)

def ValidKernel (L : Layout V F) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ) : Prop :=
  ∀i : Σ f,I f, RowKernel L.coords L.C (L.owner i.1) (fun v => (row i v).eval t)

noncomputable def groupValue (L : Layout V F) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (B : Finset V)
    (g : Fin L.ng) (x : layoutBits L) : R[X] :=
  C (∏ v, weight (L.coords ⟨g,v⟩) (decide (v∈x g))) *
    ∏ f∈Finset.univ.filter (fun f => L.owner f=g),
      MvPolynomial.eval₂Hom C (fun i => argument row t (joinBits L.coords x) B ⟨f,i⟩) (φ f)

omit [Fintype F] in
theorem stable_argument (L : Layout V F) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (hk : ValidKernel L row t) (i : Σ f,I f) (B : Finset V) (x y : layoutBits L)
    (own : x (L.owner i.1)=y (L.owner i.1))
    (tags : ∀h, measure L.C L.D L.norm h (x h)=measure L.C L.D L.norm h (y h)) :
    argument (R := R) row t (joinBits L.coords x) B i=argument row t (joinBits L.coords y) B i := by
  have eq := base_stable L.coords L.C L.D L.norm (L.owner i.1) (fun v => (row i v).eval t) (hk i) x y own tags
  simp only [argument,MainJets.evaluate_argument]
  congr 2
  have hh := congrArg (algebraMap ℚ R) eq
  simpa only [map_sum,castRows,Polynomial.eval_map,Polynomial.eval₂_hom] using hh

theorem group_stable (L : Layout V F) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (hk : ValidKernel L row t) (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (B : Finset V) :
    Stable (measure L.C L.D L.norm) (groupValue L row t φ weight B) := by
  intro g x y own tags
  unfold groupValue
  rw [own]
  congr 1
  apply Finset.prod_congr rfl
  intro f hf
  have ho : L.owner f=g := (Finset.mem_filter.mp hf).2
  apply congrArg (fun r => MvPolynomial.eval₂Hom C r (φ f))
  funext i
  exact stable_argument L row t hk ⟨f,i⟩ B x y (by change x (L.owner f)=y (L.owner f); rw [ho]; exact own) tags

theorem group_product (L : Layout V F) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (B : Finset V) (x : layoutBits L) :
    ∏ g, groupValue L row t φ weight B g x =
      MainJets.evaluateAux B
        (MainOrigin.lifted (whole φ) (castRows row) (mark weight) (algebraMap ℚ R t) (joinBits L.coords x)) := by
  classical
  simp only [groupValue,Finset.prod_mul_distrib,←map_prod]
  rw [MainOrigin.lifted,map_mul]
  congr 1
  · rw [mark,prod_coordinates]
    simp [MainJets.evaluateAux]
  · rw [whole,map_prod,map_prod]
    simp only [MvPolynomial.eval₂Hom_rename,MvPolynomial.map_eval₂Hom]
    have hc : (MainJets.evaluateAux B).comp (MainJets.constantMap (R := R) (V := V))=C := by
      ext a
      simp [MainJets.evaluateAux,MainJets.constantMap]
    rw [hc]
    exact Finset.prod_fiberwise_of_maps_to (g := L.owner) (fun _ _ => Finset.mem_univ _) _

def fixed (L : Layout V F) (E : Finset V) (g : Fin L.ng) :=
  Finset.univ.filter (fun x : Finset (Fin (L.size g)) => splitBits L.coords E g⊆x)

noncomputable def scan (L : Layout V F) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (E B : Finset V) : R[X] :=
  ∑ y, (tupleScan L.order (measure L.C L.D L.norm) (fixed L E) (groupValue L row t φ weight B) y).1

theorem scan_eq (L : Layout V F) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (hk : ValidKernel L row t) (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (E B : Finset V) :
    scan L row t φ weight E B =
      ∑ A∈Finset.univ.filter (fun A : Finset V => E⊆A),
        MainJets.evaluateAux B (MainOrigin.lifted (whole φ) (castRows row) (mark weight) (algebraMap ℚ R t) A) := by
  rw [scan,scan_value _ _ _ _ (group_stable L row t hk φ weight B)]
  simp_rw [group_product]
  let Fval (A : Finset V) :=
    MainJets.evaluateAux B (MainOrigin.lifted (whole φ) (castRows row) (mark weight) (algebraMap ℚ R t) A)
  let all (x : layoutBits L) := if E⊆joinBits L.coords x then Fval (joinBits L.coords x) else 0
  calc
    _ = ∑ x, all x := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp [fixed,Fintype.mem_piFinset,subset_join]
    _ = ∑ A, all (splitBits L.coords A) := ((bitEquiv L.coords).sum_comp all).symm
    _ = _ := by simp [all,join_split,Fval,Finset.sum_filter]

end Paper7.MainGroups

#print axioms Paper7.MainGroups.group_stable
#print axioms Paper7.MainGroups.group_product
#print axioms Paper7.MainGroups.scan_eq
