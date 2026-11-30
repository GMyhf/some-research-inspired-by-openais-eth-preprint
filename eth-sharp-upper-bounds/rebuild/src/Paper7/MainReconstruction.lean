import Paper7.MainGroupFactors
import Mathlib.RingTheory.AdjoinRoot

/-! All Taylor coordinates at a node share one scan per correction. The group
products and signed additions take place in the actual ring R[z]/(z^J). -/

namespace Paper7.MainReconstruction
open scoped BigOperators Polynomial
open Polynomial MainGroups MainMeasurements MainScan

variable {V F R : Type} [Fintype V] [DecidableEq V] [Fintype F] [CommRing R] [Algebra ℚ R]
variable {I : F→Type}

abbrev Jet (R : Type) [CommRing R] (J : ℕ) := AdjoinRoot ((X:R[X])^J)

noncomputable def takeJet (J : ℕ) : R[X]→+*Jet R J := AdjoinRoot.mk (X^J)

noncomputable def readJet (J : ℕ) (j : Fin J) (u : Jet R J) : R :=
  (AdjoinRoot.modByMonicHom (monic_X_pow J) u).coeff j.val

omit [Algebra ℚ R] in
theorem read_take (J : ℕ) (j : Fin J) (p : R[X]) : readJet J j (takeJet J p)=p.coeff j.val := by
  rw [readJet,takeJet,AdjoinRoot.modByMonicHom_mk,modByMonic_eq_sub_mul_div _ (monic_X_pow _),
    coeff_sub,coeff_X_pow_mul',if_neg (Nat.not_le.mpr j.isLt),sub_zero]

/-- Direct evaluation at quotient-valued arguments, including the group mark. -/
noncomputable def jetGroup (L : Layout V F) (J : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (B : Finset V)
    (g : Fin L.ng) (x : layoutBits L) : Jet R J :=
  (takeJet J) (C (∏ v, weight (L.coords ⟨g,v⟩) (decide (v∈x g)))) *
    ∏ f∈Finset.univ.filter (fun f => L.owner f=g),
      MvPolynomial.eval₂Hom ((takeJet J).comp C) (fun i =>
        takeJet J (argument row t (joinBits L.coords x) B ⟨f,i⟩)) (φ f)

theorem jetGroup_eq (L : Layout V F) (J : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (B : Finset V)
    (g : Fin L.ng) (x : layoutBits L) :
    jetGroup L J row t φ weight B g x=takeJet J (groupValue L row t φ weight B g x) := by
  simp only [jetGroup,groupValue,map_mul,map_prod,MvPolynomial.map_eval₂Hom]

noncomputable def run (L : Layout V F) (J : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (E B : Finset V) : Jet R J :=
  ∑ y, (tupleScan L.order (measure L.C L.D L.norm) (fixed L E) (jetGroup L J row t φ weight B) y).1

theorem run_eq (L : Layout V F) (J : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ) (hk : ValidKernel L row t)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (E B : Finset V) :
    run L J row t φ weight E B=takeJet J (scan L row t φ weight E B) := by
  have stable : Stable (measure L.C L.D L.norm) (jetGroup L J row t φ weight B) := by
    intro g x y own tags
    rw [jetGroup_eq,jetGroup_eq,group_stable L row t hk φ weight B g x y own tags]
  rw [run,scan_value _ _ _ _ stable,scan,scan_value _ _ _ _ (group_stable L row t hk φ weight B),map_sum]
  simp only [map_prod,jetGroup_eq]

noncomputable def node (L : Layout V F) (q : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) : Jet R (q+1) :=
  ∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), ∑ D∈E.powerset,
    takeJet (q+1) (C ((-1:R)^D.card)) * run L (q+1) row t φ weight E (E \ D)

theorem node_coordinates (L : Layout V F) (q : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (hk : ValidKernel L row t) (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) (j : Fin (q+1)) :
    readJet (q+1) j (node L q row t φ weight) =
      (taylor (algebraMap ℚ R t) (MainOrigin.countPoly (whole φ) (castRows row) (mark weight))).coeff j.val := by
  rw [MainOrigin.jet_scan_at _ _ _ _ j.val q (Nat.le_of_lt_succ j.isLt),node]
  have eq : (∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), ∑ D∈E.powerset,
      takeJet (q+1) (C ((-1:R)^D.card)) * run L (q+1) row t φ weight E (E \ D)) =
      takeJet (q+1) (∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), ∑ D∈E.powerset,
        C ((-1:R)^D.card)*scan L row t φ weight E (E \ D)) := by simp only [map_sum,map_mul,run_eq L _ row t hk]
  rw [eq,read_take]
  simp only [finset_sum_coeff,coeff_C_mul,scan_eq L row t hk]

/-- The source theorem for a supplied layout at each node. The same truncated
node object serves every j, even when the node partitions are different. -/
theorem exact {T : Type} [Fintype T] [DecidableEq T] (points : T→ℚ) (ht : Function.Injective points)
    (L : T→Layout V F) (q b : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (coord : (Σ f,I f)→V)
    (restore : ∀ i v, (row i v).eval 0 = if v=coord i then 1 else 0)
    (degree : ∀i v, (row i v).natDegree≤b) (kernel : ∀k,ValidKernel (L k) row (points k))
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R)
    (capacity : (whole φ).totalDegree*b < Fintype.card T*(q+1)) :
    ∑ A, mark weight A * MvPolynomial.eval (fun i => MainDifferences.point A (coord i)) (whole φ) =
      ∑ k, ∑ j : Fin (q+1), algebraMap ℚ R (MainHermite.weight points ht (q+1) k j) *
        readJet (q+1) j (node (L k) q row (points k) φ weight) := by
  have h0 (i : Σ f,I f) (v:V) : (castRows (R := R) row i v).eval 0 = if v=coord i then 1 else 0 := by
    rw [← coeff_zero_eq_eval_zero,castRows,coeff_map,coeff_zero_eq_eval_zero,restore]
    split <;> simp
  have hb i v : (castRows (R := R) row i v).natDegree≤b := natDegree_map_le.trans (degree i v)
  rw [← MainOrigin.origin_restores (whole φ) (castRows row) (mark weight) coord h0]
  rw [MainHermite.algebra_origin points ht (q+1) _ (by
    exact (degree_le_of_natDegree_le (MainOrigin.count_degree _ _ _ b hb)).trans_lt (WithBot.coe_lt_coe.mpr capacity))]
  simp only [node_coordinates _ _ _ _ (kernel _)]

end Paper7.MainReconstruction

#print axioms Paper7.MainReconstruction.read_take
#print axioms Paper7.MainReconstruction.node_coordinates
#print axioms Paper7.MainReconstruction.exact
