import Paper7.NormalBarrierBalancedWitness
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! The full-rank alternating polarization on the original 2m paired
coordinates bounds both constant affine slices and all hidden quotients
of the same half-density predicate. -/

noncomputable section
namespace Paper7.NormalBarrier.BalancedWitness

open QuadraticVerifier
open scoped BigOperators Classical

def quadratic (u : PairSpace m) := dot u.1 u.2

private theorem dot_sum_left (u v t : X m) : dot (u+v) t = dot u t + dot v t :=
  QuadraticVerifier.dot_add _ _ _

private theorem dot_commute (u v : X m) : dot u v = dot v u := by
  unfold dot
  apply Finset.sum_congr rfl
  intro _ _
  apply mul_comm

private theorem dot_sum_right (u v t : X m) : dot u (v+t) = dot u v + dot u t := by
  rw [dot_commute u, dot_sum_left, dot_commute v, dot_commute t]

private theorem dot_smul_left (c : F) (u v : X m) : dot (c • u) v = c * dot u v :=
  QuadraticVerifier.dot_scale _ _ _

private theorem dot_smul_right (c : F) (u v : X m) : dot u (c • v) = c * dot u v := by
  rw [dot_commute u, dot_smul_left, dot_commute v]

def polar (m : ℕ) : LinearMap.BilinForm F (PairSpace m) :=
  LinearMap.mk₂ F (fun a b => dot a.1 b.2 + dot b.1 a.2)
    (by intro a b t; change dot (a.1+b.1) t.2 + dot t.1 (a.2+b.2) = _
        rw [dot_sum_left,dot_sum_right]; ring)
    (by intro c a t; change dot (c • a.1) t.2 + dot t.1 (c • a.2) = c * _
        rw [dot_smul_left,dot_smul_right]; ring)
    (by intro a b t; change dot a.1 (b.2+t.2) + dot (b.1+t.1) a.2 = _
        rw [dot_sum_left,dot_sum_right]; ring)
    (by intro c a t; change dot a.1 (c • t.2) + dot (c • t.1) a.2 = c * _
        rw [dot_smul_left,dot_smul_right]; ring)

theorem polar_apply (a b : PairSpace m) : polar m a b = dot a.1 b.2 + dot b.1 a.2 := rfl

theorem polar_symmetric (a b : PairSpace m) : polar m a b = polar m b a := add_comm _ _

private theorem dot_unit (u : X m) (i : Fin m) : dot u (Pi.single i 1) = u i := by
  simp [dot,Pi.single_apply,mul_ite]

theorem polar_nondegenerate (m : ℕ) : (polar m).Nondegenerate := by
  intro a orth
  apply Prod.ext
  · funext i
    have eq := orth (0,Pi.single i 1)
    rw [polar_apply] at eq
    change dot a.1 (Pi.single i 1) + dot 0 a.2 = 0 at eq
    rw [dot_unit] at eq
    simpa [dot] using eq
  · funext i
    have eq := orth (Pi.single i 1,0)
    rw [polar_apply] at eq
    change dot a.1 0 + dot (Pi.single i 1) a.2 = 0 at eq
    rw [dot_commute (Pi.single i 1),dot_unit] at eq
    simpa [dot] using eq

theorem quad_add (a b : PairSpace m) :
    quadratic (a+b) = quadratic a + quadratic b + polar m a b := by
  change dot (a.1+b.1) (a.2+b.2) = dot a.1 a.2 + dot b.1 b.2 + _
  rw [dot_sum_left,dot_sum_right,dot_sum_right,polar_apply]
  ring

theorem second_difference (p a b : PairSpace m) :
    quadratic ((p+a)+b) - quadratic (p+a) - quadratic (p+b) + quadratic p = polar m a b := by
  rw [quad_add (p+a) b,quad_add p b,map_add]
  simp only [LinearMap.add_apply]
  ring

theorem pair_dimension (m : ℕ) : Module.finrank F (PairSpace m) = 2*m := by
  rw [Module.finrank_prod]
  simp only [X,Module.finrank_fin_fun,two_mul]

/-- Every affine subspace on which the paired quadratic is constant has
dimension at most m. The translate is arbitrary. -/
theorem isotropic_dimension (S : Submodule F (PairSpace m)) (p : PairSpace m)
    (constant : ∀ t ∈ S, quadratic (p+t) = quadratic p) : Module.finrank F S ≤ m := by
  have zero (a : S) : (polar m) a.val ∈ S.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro b hb
    have eq := second_difference p a.val b
    rw [add_assoc,constant (a.val+b) (S.add_mem a.property hb),constant a.val a.property,constant b hb] at eq
    exact eq.symm.trans (by ring)
  let into := (LinearMap.comp (polar m : PairSpace m →ₗ[F] Module.Dual F (PairSpace m)) S.subtype).codRestrict S.dualAnnihilator zero
  have inj : Function.Injective (polar m) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun a ha => polar_nondegenerate m a (fun b => DFunLike.congr_fun ha b)))
  have includes : Function.Injective into := by
    intro a b eq
    exact Subtype.ext (inj (congrArg Subtype.val eq))
  have le := LinearMap.finrank_le_finrank_of_injective includes
  have total := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rw [pair_dimension] at total
  omega

def yInclusion (w m : ℕ) : PairSpace m →ₗ[F] Domain w m :=
  (LinearMap.inr F (X w) (PairSpace m × F)).comp (LinearMap.inl F (PairSpace m) F)

theorem y_translation (C : X w → F) (z : Domain w m) (y : PairSpace m) :
    value C (z+yInclusion w m y) = z.2.2 + (C z.1 + quadratic (z.2.1+y)) := by
  change (z.2.2+0) + (C (z.1+0) + dot (z.2.1.1+y.1) (z.2.1.2+y.2)) =
    z.2.2 + (C z.1 + dot (z.2.1.1+y.1) (z.2.1.2+y.2))
  simp only [add_zero]

/-- Every genuine nonempty affine flat, given by a point and its full
direction, has codimension at least m if all its points are accepted. -/
theorem affine_codimension (C : X w → F) (U : Submodule F (Domain w m)) (z : Domain w m)
    (accepts : ∀ t ∈ U, value C (z+t) = 1) :
    m ≤ Module.finrank F (Domain w m ⧸ U) := by
  let L := U.mkQ.comp (yInclusion w m)
  have iso := isotropic_dimension (LinearMap.ker L) z.2.1 (by
    intro y hy
    have ker : U.mkQ (yInclusion w m y) = 0 := LinearMap.mem_ker.mp hy
    have member : yInclusion w m y ∈ U := (Submodule.Quotient.mk_eq_zero U).mp ker
    have eq := (accepts _ member).trans (accepts 0 U.zero_mem).symm
    rw [add_zero,y_translation] at eq
    change z.2.2 + (C z.1 + quadratic (z.2.1+y)) = z.2.2 + (C z.1 + quadratic z.2.1) at eq
    exact add_left_cancel (add_left_cancel eq))
  have rank := L.finrank_range_add_finrank_ker
  rw [pair_dimension] at rank
  have less := Submodule.finrank_le (LinearMap.range L)
  omega

/-- A hidden linear quotient representing the actual whole predicate
must distinguish every vector in the original 2m paired coordinates. -/
theorem quotient_dimension {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (C : X w → F) (L : Domain w m →ₗ[F] V) (g : V → F)
    (implements : ∀ z, value C z = g (L z)) : 2*m ≤ Module.finrank F V := by
  let Y := L.comp (yInclusion w m)
  have kernel : LinearMap.ker Y = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have per (p : PairSpace m) : quadratic (p+y) = quadratic p := by
      let z : Domain w m := (0,p,0)
      have eq : value C (z+yInclusion w m y) = value C z := by
        rw [implements,implements,map_add,show L (yInclusion w m y)=0 from hy,add_zero]
      rw [y_translation] at eq
      change (0:F) + (C 0 + quadratic (p+y)) = 0 + (C 0 + quadratic p) at eq
      exact add_left_cancel (add_left_cancel eq)
    apply polar_nondegenerate m y
    intro p
    have eq := second_difference (0 : PairSpace m) p y
    simp only [zero_add,per] at eq
    have qy : quadratic y = quadratic (0 : PairSpace m) := by simpa using per 0
    rw [qy] at eq
    exact (polar_symmetric y p).trans (eq.symm.trans (by ring))
  have rank := Y.finrank_range_add_finrank_ker
  rw [kernel,finrank_bot,Nat.add_zero,pair_dimension] at rank
  rw [←rank]
  exact Submodule.finrank_le _

end Paper7.NormalBarrier.BalancedWitness

#print axioms Paper7.NormalBarrier.BalancedWitness.isotropic_dimension
#print axioms Paper7.NormalBarrier.BalancedWitness.affine_codimension
#print axioms Paper7.NormalBarrier.BalancedWitness.quotient_dimension
