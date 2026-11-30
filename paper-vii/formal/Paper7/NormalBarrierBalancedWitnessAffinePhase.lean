import Paper7.NormalBarrierBalancedWitnessPivots
import Paper7.NormalBarrierBalancedWitnessMask

/-! Multiplying affine-linear coordinate forms after an arbitrary affine
change produces a genuine ANF of degree at most two. Coefficients with
equal supports are added in the binary field. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessAffinePhase
open QuadraticVerifier WitnessSampling WitnessPivots BalancedWitness
open scoped BigOperators Classical

abbrev Table (w : ℕ) := WitnessPins.Coeff (Fin w)

def term (u : Finset (Fin w)) (a : F) (s : Finset (Fin w)) : F := if s=u then a else 0

theorem term_eval (u : Finset (Fin w)) (a : F) (z : Finset (Fin w)) :
    anf (term u a) z = if u⊆z then a else 0 := by simp [anf,term]

theorem sum_eval {K : Type*} [Fintype K] (v : K → Table w) (z : Finset (Fin w)) :
    anf (fun s => ∑ i, v i s) z = ∑ i, anf (v i) z := Finset.sum_comm

theorem add_eval (a b : Table w) (z : Finset (Fin w)) :
    anf (fun s => a s+b s) z = anf a z+anf b z := Finset.sum_add_distrib

def affineCoeff (L : X w →ₗ[F] F) (v : F) (s : Finset (Fin w)) : F :=
  term ∅ v s + ∑ i, term {i} (L (Pi.basisFun F (Fin w) i)) s

theorem affine_eval (L : X w →ₗ[F] F) (v : F) (z : Finset (Fin w)) :
    anf (affineCoeff L v) z = L (WitnessSampling.coordinates w z)+v := by
  have sum := congrArg L ((Pi.basisFun F (Fin w)).sum_repr (WitnessSampling.coordinates w z))
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at sum
  rw [←sum]
  change anf (fun s => _+_) z = _
  rw [add_eval,sum_eval,term_eval,if_pos (Finset.empty_subset _),add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [term_eval,Finset.singleton_subset_iff,coordinates_apply]
  split_ifs <;> simp

theorem affine_degree (L : X w →ₗ[F] F) (v : F) : degreeAtMost 1 (affineCoeff L v) := by
  intro s large
  have z : s≠∅ := fun e => by simp [e] at large
  have no (i : Fin w) : s≠{i} := fun e => by simp [e] at large
  simp [affineCoeff,term,z,no]

theorem product_degree (f g : Table w) (df : degreeAtMost 1 f) (dg : degreeAtMost 1 g) :
    degreeAtMost 2 (WitnessPins.multiply f g) := by
  intro s big
  by_contra nz
  obtain ⟨u,hu,v,hv,eq⟩ := WitnessPins.monomial_factors f g
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩)
  have small (t : Finset (Fin w)) (a : Table w) (d : degreeAtMost 1 a) (h : t∈supportOf a) :
      t.card≤1 := by by_contra! gt; exact (Finset.mem_filter.mp h).2 (d t gt)
  rw [←eq] at big
  have := (Finset.card_union_le u v).trans (Nat.add_le_add (small u f df hu) (small v g dg hv))
  omega

def bCoord (w m : ℕ) : Domain w m →ₗ[F] F where
  toFun t := t.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def uCoord (w m : ℕ) (i : Fin m) : Domain w m →ₗ[F] F where
  toFun t := t.2.1.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vCoord (w m : ℕ) (i : Fin m) : Domain w m →ₗ[F] F where
  toFun t := t.2.1.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordCoeff (D : X w →ₗ[F] Domain w m) (o : Domain w m)
    (f : Domain w m →ₗ[F] F) := affineCoeff (f.comp D) (f o)

theorem coord_eval (D : X w →ₗ[F] Domain w m) (o : Domain w m)
    (f : Domain w m →ₗ[F] F) (z : Finset (Fin w)) :
    anf (coordCoeff D o f) z = f (D (WitnessSampling.coordinates w z)+o) := by
  rw [coordCoeff,affine_eval,map_add,LinearMap.comp_apply]

def mask (D : X w →ₗ[F] Domain w m) (o : Domain w m) (s : Finset (Fin w)) : F :=
  term ∅ 1 s + (coordCoeff D o (bCoord w m) s + ∑ i, WitnessPins.multiply
    (coordCoeff D o (uCoord w m i)) (coordCoeff D o (vCoord w m i)) s)

def phaseValue (z : Domain w m) := z.2.2 + dot z.2.1.1 z.2.1.2

theorem mask_eval (D : X w →ₗ[F] Domain w m) (o : Domain w m) (z : Finset (Fin w)) :
    anf (mask D o) z = 1 + phaseValue (D (WitnessSampling.coordinates w z)+o) := by
  change anf (fun s => _+(_+_)) z=_
  rw [add_eval,add_eval,term_eval,if_pos (Finset.empty_subset _),sum_eval,coord_eval]
  simp_rw [WitnessPins.multiply_eval,coord_eval]
  rfl

theorem mask_degree (D : X w →ₗ[F] Domain w m) (o : Domain w m) : degreeAtMost 2 (mask D o) := by
  intro s big
  have b := affine_degree ((bCoord w m).comp D) ((bCoord w m) o) s (by omega)
  have prod (i : Fin m) := product_degree (coordCoeff D o (uCoord w m i)) (coordCoeff D o (vCoord w m i))
    (affine_degree _ _) (affine_degree _ _) s big
  have non : s≠∅ := fun e => by simp [e] at big
  simp only [mask,term,if_neg non,coordCoeff,b,zero_add]
  exact Finset.sum_eq_zero (fun i _ => prod i)

end Paper7.NormalBarrier.WitnessAffinePhase

#print axioms Paper7.NormalBarrier.WitnessAffinePhase.mask_eval
#print axioms Paper7.NormalBarrier.WitnessAffinePhase.mask_degree
