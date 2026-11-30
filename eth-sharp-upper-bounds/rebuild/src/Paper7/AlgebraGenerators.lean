import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! A nilpotent element with principal ideal ring quotient bounds all ideal
generator counts. The second induction lifts this bound to submodules of
every finite Cartesian power. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- An internal generating family. Requiring the vectors to lie in the
submodule is essential when this certificate is used for a diagonal table. -/
def GeneratedByIndex {M : Type*} [AddCommGroup M] [Module R M] (S : Submodule R M)
    (ι : Type*) [Fintype ι] : Prop :=
  ∃ g : ι → M, (∀ i, g i ∈ S) ∧ ∀ x ∈ S, ∃ c : ι → R, x = ∑ i, c i • g i

private theorem lift_single_generator {S : Type*} [CommRing S] [IsPrincipalIdealRing S]
    (π : R) (φ : R →+* S) (hsur : Function.Surjective φ)
    (hk : ∀ x, φ x = 0 → π ∣ x) (I : Ideal R) :
    ∃ g ∈ I, ∀ x ∈ I, ∃ c y : R, x = c * g + π * y ∧ π * y ∈ I := by
  classical
  let J := Ideal.map φ I
  obtain ⟨g, hg, hgφ⟩ := (Ideal.mem_map_iff_of_surjective φ hsur).mp
    (Submodule.IsPrincipal.generator_mem J)
  refine ⟨g, hg, ?_⟩
  intro x hx
  obtain ⟨b, hb⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator J).mp
    (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c, hc⟩ := hsur b
  have hz : φ (x - c * g) = 0 := by
    rw [map_sub, map_mul, hc, hgφ, hb, smul_eq_mul, sub_self]
  obtain ⟨y, hy⟩ := hk _ hz
  exact ⟨c, y, by rw [← hy]; ring, hy ▸ I.sub_mem hx (I.mul_mem_left _ hg)⟩

/-- A quantitative lifting theorem. The remainder after n layers is
divisible by π^n, without requiring it to vanish until the last step. -/
theorem ideal_generators_mod_power {S : Type*} [CommRing S] [IsPrincipalIdealRing S]
    (π : R) (φ : R →+* S) (hsur : Function.Surjective φ)
    (hk : ∀ x, φ x = 0 → π ∣ x) (n : ℕ) (I : Ideal R) :
    ∃ g : Fin n → R, (∀ i, g i ∈ I) ∧ ∀ x ∈ I,
      ∃ (c : Fin n → R) (z : R), x = (∑ i, c i * g i) + π ^ n * z := by
  induction n generalizing I with
  | zero =>
    exact ⟨Fin.elim0, (fun i => Fin.elim0 i), fun x _ => ⟨Fin.elim0, x, by simp⟩⟩
  | succ n ih =>
    obtain ⟨g, hg, liftg⟩ := lift_single_generator π φ hsur hk I
    let J : Ideal R := Submodule.comap (LinearMap.mulLeft R π) I
    obtain ⟨v, hv, spanv⟩ := ih J
    refine ⟨Fin.cons g (fun i => π * v i), Fin.cases hg (fun i => hv i), ?_⟩
    intro x hx
    obtain ⟨a, y, hxy, hy⟩ := liftg x hx
    obtain ⟨c, z, hzy⟩ := spanv y hy
    refine ⟨Fin.cons a c, z, ?_⟩
    rw [hxy, hzy, Fin.sum_univ_succ, pow_succ, mul_add, Finset.mul_sum]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have heq : (∑ i, π * (c i * v i)) = ∑ i, c i * (π * v i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    ring

theorem ideal_generators_of_nilpotent {S : Type*} [CommRing S] [IsPrincipalIdealRing S]
    (π : R) (φ : R →+* S) (hsur : Function.Surjective φ)
    (hk : ∀ x, φ x = 0 → π ∣ x) (n : ℕ) (hzero : π ^ n = 0) (I : Ideal R) :
    GeneratedByIndex I (Fin n) := by
  obtain ⟨g, hg, hspan⟩ := ideal_generators_mod_power π φ hsur hk n I
  refine ⟨g, hg, ?_⟩
  intro x hx
  obtain ⟨c, z, he⟩ := hspan x hx
  exact ⟨c, by simpa [hzero, smul_eq_mul] using he⟩

private def zeroCons (R : Type*) [CommRing R] (h : ℕ) :
    (Fin h → R) →ₗ[R] (Fin (h+1) → R) where
  toFun v := Fin.cons 0 v
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp

/-- If each ideal has d generators, every submodule of R^h has hd
generators. Each chosen generator belongs to the input submodule. -/
theorem submodule_generators_of_ideal_generators (d : ℕ)
    (hideal : ∀ I : Ideal R, GeneratedByIndex I (Fin d))
    (h : ℕ) (M : Submodule R (Fin h → R)) : GeneratedByIndex M (Fin h × Fin d) := by
  classical
  induction h with
  | zero =>
    refine ⟨fun t => t.1.elim0, fun t => t.1.elim0, fun x _ => ⟨0, ?_⟩⟩
    exact Subsingleton.elim _ _
  | succ h ih =>
    let pr : (Fin (h+1) → R) →ₗ[R] R := LinearMap.proj 0
    let J := M.map pr
    obtain ⟨v, hv, hspan⟩ := hideal J
    choose g hg hproj using (fun i => (show ∃ x ∈ M, pr x = v i from hv i))
    let ins := zeroCons R h
    let K := M.comap ins
    obtain ⟨w, hw, htail⟩ := ih K
    let gens (t : Fin (h+1) × Fin d) : Fin (h+1) → R := Fin.cases (g t.2) (fun j => ins (w (j,t.2))) t.1
    refine ⟨gens, ?_, ?_⟩
    · rintro ⟨i,j⟩
      cases i using Fin.cases with
      | zero => exact hg j
      | succ i => exact hw (i,j)
    · intro x hx
      obtain ⟨c, hc⟩ := hspan (pr x) (Submodule.mem_map_of_mem hx)
      let u := ∑ j, c j • g j
      have hu : u ∈ M := M.sum_mem (fun j _ => M.smul_mem _ (hg j))
      have hu0 : pr x = pr u := by simpa [u, hproj] using hc
      let y : Fin h → R := fun i => (x - u) i.succ
      have hy : ins y = x - u := by
        funext i
        cases i using Fin.cases with
        | zero =>
          change (0 : R) = x 0 - u 0
          exact (sub_eq_zero.mpr hu0).symm
        | succ i => rfl
      have hyK : y ∈ K := by change ins y ∈ M; rw [hy]; exact M.sub_mem hx hu
      obtain ⟨b, hb⟩ := htail y hyK
      let a (t : Fin (h+1) × Fin d) : R := Fin.cases (c t.2) (fun i => b (i,t.2)) t.1
      refine ⟨a, ?_⟩
      have hyt : (∑ t, b t • ins (w t)) = x - u := by
        rw [← hy, hb, map_sum]
        simp
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
      change x = u + ∑ i : Fin h, ∑ j : Fin d, b (i,j) • ins (w (i,j))
      rw [Fintype.sum_prod_type] at hyt
      rw [hyt, add_sub_cancel]

#print axioms ideal_generators_mod_power
#print axioms ideal_generators_of_nilpotent
#print axioms submodule_generators_of_ideal_generators

end Paper7.AlgebraCapacity
