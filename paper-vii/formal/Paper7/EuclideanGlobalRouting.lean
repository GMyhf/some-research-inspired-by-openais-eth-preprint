import Paper7.EuclideanLabelReindex
import Paper7.EuclideanRoutedContraction

/-! An equality tensor on each physical edge is first grouped at its two
suppliers. Their tensor product is the independent bond array. Applying the
actual local coefficient matrices and moving each exposed coordinate once
gives the charged route. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice EuclideanCuts
open scoped BigOperators Classical

variable {I S J : Type} {K H : Type*} [Field K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [Fintype J] (n : J → ℕ) (endpt : J → Bool → S)

def edgeAxes (j : J) : Format S := fiberAxes (fun _ : Bool => finAxis (n j)) (endpt j)

def edgeTable (j : J) : Coeff K (edgeAxes n endpt j) := group _ (endpt j) (wire (K := K) (n j))

def bonds : Coeff K (productAxes (edgeAxes n endpt)) := Routed.bondTensor n endpt

theorem bonds_product : bonds (K := K) n endpt = finiteProduct (edgeAxes n endpt) (edgeTable n endpt) := by
  funext z
  change (if Routed.Valid n endpt z then 1 else 0) =
    ∏ j, if z (endpt j false) j false rfl = z (endpt j true) j true rfl then (1 : K) else 0
  rw [Fintype.prod_boole]
  by_cases good : Routed.Valid n endpt z
  · exact (if_pos good).trans (if_pos (show ∀ j, _ from good)).symm
  · exact (if_neg good).trans (if_neg (show ¬ ∀ j, _ from good)).symm

omit [Fintype J] in
theorem edge_nonzero (j : J) (hj : 1 ≤ n j) : edgeTable (K := K) n endpt j ≠ 0 := by
  intro hz
  let a : Fin (n j) := ⟨0,hj⟩
  have evaluated : edgeTable (K := K) n endpt j (fun _ _ _ => a) = 1 := by
    unfold edgeTable group wire
    exact if_pos rfl
  exact one_ne_zero (evaluated.symm.trans (congrFun hz _))

variable [Fintype S] [Nonempty S]

theorem bonds_price (P : Placed K H) (x : S → H) (positive : ∀ j, 1 ≤ n j) :
    P.price x _ (bonds n endpt) =
      ∑ j, dist (x (endpt j false)) (x (endpt j true)) * logDim (n j) := by
  rw [bonds_product, P.independent x _ _ (fun j => edge_nonzero n endpt j (positive j))]
  apply Finset.sum_congr rfl
  intro j _
  change P.price x _ (group _ (endpt j) (wire (n j))) = _
  rw [← P.regroup, P.pairWire]
  rfl

variable {E : Type*} [Fintype E]

abbrev Ends (E : Type*) [Fintype E] := Fin (Fintype.card E) × Bool

def terminalAxes (q : E → ℕ) : Format (Ends E) := fun i => finAxis (q ((Fintype.equivFin E).symm i.1))

def labels (q : E → ℕ) : EuclideanCuts.Labels q ≃ SignalPrice.Labels (terminalAxes q) :=
  (Equiv.piCongrLeft' (fun e => Bool → Fin (q e)) (Fintype.equivFin E)).trans
    { toFun := fun y i => y i.1 i.2
      invFun := fun y i b => y (i,b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def pack (q : E → ℕ) (T : EuclideanCuts.Tensor q K) : Coeff K (terminalAxes q) := T ∘ (labels q).symm

omit [Field K] in
theorem pack_labels (q : E → ℕ) (T : EuclideanCuts.Tensor q K) (y : EuclideanCuts.Labels q) :
    pack q T (labels q y) = T y := (congrArg T ((labels q).symm_apply_apply y))

def ownerOf (owner : E → Bool → S) (i : Ends E) := owner ((Fintype.equivFin E).symm i.1) i.2

def atSupplier (q : E → ℕ) (owner : E → Bool → S) (s : S)
    (z : (fiberAxes (terminalAxes q) (ownerOf owner) s).ix) : Local q owner s :=
  fun e b h => Fin.cast (congrArg q ((Fintype.equivFin E).symm_apply_apply e))
    (z ((Fintype.equivFin E) e,b) (by simpa [ownerOf] using h))

omit [Fintype S] [Nonempty S] in
theorem atSupplier_labels (q : E → ℕ) (owner : E → Bool → S) (s : S) (y : EuclideanCuts.Labels q) :
    atSupplier q owner s (fun i _ => labels q y i) = fun e b _ => y e b := by
  funext e b _
  apply Fin.ext
  simp [atSupplier, labels, Equiv.piCongrLeft']
  exact congrArg (fun i => (y i b).val) ((Fintype.equivFin E).symm_apply_apply e)

private theorem sum_same_values {M R : Type*} [AddCommMonoid R] (left right : Fintype M)
    (f g : M → R) (agree : ∀ z, f z = g z) :
    (@Finset.univ M left).sum f = (@Finset.univ M right).sum g := by
  cases Subsingleton.elim left right
  exact Finset.sum_congr rfl fun z _ => agree z

omit [Nonempty S] in
theorem restriction_of_contraction [DecidableEq J]
    (q : E → ℕ) (owner : E → Bool → S)
    (F : (s : S) → Local q owner s → Local n endpt s → K) :
    group _ (ownerOf owner) (pack q (contraction q n owner endpt F)) =
      localImage (fun s z a => F s (atSupplier q owner s a) z) (bonds n endpt) := by
  funext z
  let a : SignalPrice.Labels (terminalAxes q) := fun i => z (ownerOf owner i) i rfl
  obtain ⟨y,hy⟩ := (labels q).surjective a
  have localEq (s : S) : atSupplier q owner s (z s) = fun e b _ => y e b := by
    calc
      _ = atSupplier q owner s (fun i _ => a i) := by
        apply congrArg (atSupplier q owner s)
        funext i h
        subst s
        rfl
      _ = _ := by rw [← hy]; exact atSupplier_labels q owner s y
  change pack q (contraction q n owner endpt F) a = _
  rw [← hy, pack_labels, Routed.contract_eq_local_image]
  unfold localImage
  refine sum_same_values _ _ _ _ (fun u => ?_)
  exact congrArg (fun v : K => Routed.bondTensor n endpt u * v)
    (Finset.prod_congr rfl fun s _ => congrArg (fun v => F s v (u s)) (localEq s).symm)

theorem routed [DecidableEq J] (P : Placed K H) (terminal : Ends E → H) (x : S → H)
    (q : E → ℕ) (positive : ∀ j, 1 ≤ n j) (owner : E → Bool → S)
    (F : (s : S) → Local q owner s → Local n endpt s → K) :
    P.price terminal _ (pack q (contraction q n owner endpt F)) ≤
      (∑ i, dist (terminal i) (x (ownerOf owner i)) * logDim (q ((Fintype.equivFin E).symm i.1))) +
      ∑ j, dist (x (endpt j false)) (x (endpt j true)) * logDim (n j) := by
  let T := pack q (contraction q n owner endpt F)
  have move := P.transport terminal (x ∘ ownerOf owner) (terminalAxes q) T
  rw [Real.dist_eq] at move
  have motion := (sub_le_iff_le_add.mp ((le_abs_self _).trans move))
  have prepared : P.price (x ∘ ownerOf owner) _ T ≤ P.price x _ (bonds n endpt) := by
    rw [P.regroup, restriction_of_contraction]
    exact P.monotone x _ _
  rw [bonds_price n endpt P x positive] at prepared
  have total := motion.trans (add_le_add le_rfl prepared)
  simpa only [T,terminalAxes,finAxis,Fintype.card_fin,Function.comp_apply] using total

#print axioms reindex_price
#print axioms bonds_price
#print axioms restriction_of_contraction
#print axioms routed

end Paper7.CitedEuclidean
