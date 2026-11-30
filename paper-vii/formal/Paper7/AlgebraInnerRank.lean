import Paper7.AlgebraSmithObservation
import Paper7.AlgebraDiagonal

/-! The inner rank at every precision is the actual least free
factorization width. The proof works over infinite residue fields as well. -/

namespace Paper7.Filtered

open AlgebraCapacity SmallBall
open scoped BigOperators Matrix

def Factors {R I J : Type*} [CommRing R] (M : Matrix I J R) (w : ℕ) : Prop :=
  ∃ L : Matrix I (Fin w) R, ∃ B : Matrix (Fin w) J R, M=L*B

/-- All terms whose weight vanishes are removed using an actual
subtype and an actual factorization through its cardinality. -/
theorem terms_factor {R I J Z : Type*} [CommRing R] [Fintype Z]
    (M : Matrix I J R) (w : Z → R) (L : I → Z → R) (B : Z → J → R)
    (he : ∀ i j, M i j=∑ z, L i z*w z*B z j) :
    Factors M (Nat.card {z // w z≠0}) := by
  classical
  let T := {z // w z≠0}
  let e := (Fintype.equivFinOfCardEq (show Fintype.card T=Nat.card T by simp [Nat.card_eq_fintype_card])).symm
  refine ⟨fun i s => L i (e s).1*w (e s).1,fun s j => B (e s).1 j,?_⟩
  ext i j
  rw [he]
  change (∑ z, L i z*w z*B z j) = ∑ s, L i (e s).1*w (e s).1*B (e s).1 j
  rw [Equiv.sum_comp e (fun u : T => L i u.1*w u.1*B u.1 j)]
  have h0 : (∑ z : {z // ¬w z≠0}, L i z.1*w z.1*B z.1 j) = 0 := by
    apply Finset.sum_eq_zero; intro z _; simp [not_not.mp z.2]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => w z≠0) (fun z => L i z*w z*B z j),h0,add_zero]

theorem factors_split_iff {R : Type*} [CommRing R] {m n k h : ℕ}
    (outer : Matrix (Fin m) (Fin k) R) (inner : Matrix (Fin k) (Fin n) R)
    (oi : Matrix (Fin k) (Fin m) R) (ii : Matrix (Fin n) (Fin k) R)
    (ho : oi*outer=1) (hi : inner*ii=1) (D : Matrix (Fin k) (Fin k) R) :
    Factors (outer*D*inner) h ↔ Factors D h := by
  constructor
  · rintro ⟨L,B,he⟩
    refine ⟨oi*L,B*ii,?_⟩
    calc
      _ = oi*(outer*D*inner)*ii := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ho,Matrix.one_mul,Matrix.mul_assoc,hi,Matrix.mul_one]
      _ = _ := by rw [he]; simp [Matrix.mul_assoc]
  · rintro ⟨L,B,rfl⟩
    exact ⟨outer*L,B*inner,by simp [Matrix.mul_assoc]⟩

private theorem principal_generators (R : Type*) [CommRing R] [IsPrincipalIdealRing R] (I : Ideal R) :
    GeneratedByIndex I (Fin 1) := by
  let g := Submodule.IsPrincipal.generator I
  refine ⟨fun _ => g,fun _ => Submodule.IsPrincipal.generator_mem _,?_⟩
  intro x hx
  have hg : g ∣ x := Ideal.mem_span_singleton.mp (I.span_singleton_generator ▸ hx)
  obtain ⟨s,hs⟩ := hg
  exact ⟨fun _ => s,by simpa [smul_eq_mul,mul_comm] using hs⟩

theorem diagonal_least {R K : Type*} [CommRing R] [Field K] [IsPrincipalIdealRing R]
    (φ : R →+* K) (hu : ∀x, φ x≠0 → IsUnit x) {k : ℕ} (w : Fin k → R) :
    IsLeast {h | Factors (Matrix.diagonal w) h} (Nat.card {i // w i≠0}) := by
  classical
  constructor
  · apply terms_factor (Matrix.diagonal w) w (fun i z => if i=z then 1 else 0) (fun z j => if z=j then 1 else 0)
    intro i j
    by_cases hij : i=j <;> simp [ite_mul,mul_ite,eq_comm,hij]
  · rintro h ⟨L,B,he⟩
    let T := {i // w i≠0}
    let e := (Fintype.equivFinOfCardEq (show Fintype.card T=Nat.card T by simp [Nat.card_eq_fintype_card])).symm
    let L' : Matrix (Fin (Nat.card T)) (Fin h) R := fun i j => L (e i).1 j
    let B' : Matrix (Fin h) (Fin (Nat.card T)) R := fun i j => B i (e j).1
    have hm i j : cutValue L' B' i j=Matrix.diagonal w (e i).1 (e j).1 := by
      exact congrFun (congrFun he.symm (e i).1) (e j).1
    have h₁ i j (hh : i≠j) : cutValue L' B' i j=0 := by
      rw [hm,Matrix.diagonal_apply_ne _ (fun he => hh (e.injective (Subtype.ext he)))]
    have h₂ i : cutValue L' B' i i≠0 := by simpa only [hm,Matrix.diagonal_apply_eq] using (e i).2
    simpa only [Nat.mul_one] using strict_diagonal_bound φ hu (principal_generators R) L' B' h₁ h₂

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {π : O} {p m n : ℕ} {P : Matrix (Fin m) (Fin n) (DVRWord O p)}

namespace WordSmith

noncomputable def visible (t : WordSmith π p P) (s : ℕ) := Nat.card {i // t.exponent i<s}
def lengthAt (t : WordSmith π p P) (s : ℕ) := ∑ i, (s-t.exponent i)

theorem reduced_weight (hπ : Irreducible π) (t : WordSmith π p P) (s : ℕ) (hs : s≤p) (i : Fin t.k) :
    truncate (O:=O) hs (t.weight i)≠0 ↔ t.exponent i<s := by
  let f := truncate (O:=O) hs
  rw [t.coefficient,map_mul]
  have hu : IsUnit (f (t.unit i)) := (t.unit i).isUnit.map _
  have hz : (f (Ideal.Quotient.mk _ (π^t.exponent i))*f (t.unit i)=0) ↔
      f (Ideal.Quotient.mk _ (π^t.exponent i))=0 := by
    constructor
    · intro h
      apply hu.mul_left_injective
      simpa using h
    · intro h; rw [h,zero_mul]
  change ¬_ ↔ _
  rw [hz]
  change ¬Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^s) (π^t.exponent i)=0 ↔ _
  rw [word_zero_iff hπ,← IsDiscreteValuationRing.addVal_le_iff_dvd,hπ.addVal_pow,hπ.addVal_pow]
  simp

/-- Inner rank proved from actual factorizations. No finiteness of the
residue field is required. -/
theorem inner_rank (hπ : Irreducible π) (t : WordSmith π p P) (s : ℕ) (hs0 : 0<s) (hs : s≤p) :
    IsLeast {h | Factors (P.map (truncate (O:=O) hs)) h} (t.visible s) := by
  classical
  let f := truncate (O:=O) hs
  let res : DVRWord O s →+* IsLocalRing.ResidueField O := Ideal.Quotient.factor (Ideal.pow_le_self hs0.ne')
  have hdet (z : DVRWord O s) (h : res z≠0) : IsUnit z := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (dvr_word_unit_iff s hs0 x).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit x).mp h)
  haveI : IsPrincipalIdealRing (DVRWord O s) := IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  let w := fun i => f (t.weight i)
  have hd := diagonal_least res hdet w
  have hN : t.visible s=Nat.card {i // w i≠0} := by
    unfold visible
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => (t.reduced_weight hπ s hs i).symm))
  rw [hN]
  have ho : t.outerInv.map f * t.outer.map f=1 := by
    rw [← Matrix.map_mul, t.outer_left_inverse,Matrix.map_one _ (map_zero f) (map_one f)]
  have hi : t.inner.map f * t.innerInv.map f=1 := by
    rw [← Matrix.map_mul,t.inner_right_inverse,Matrix.map_one _ (map_zero f) (map_one f)]
  have hm : P.map f=(t.outer.map f)*Matrix.diagonal w*(t.inner.map f) := by
    calc
      _ = (t.outer*Matrix.diagonal t.weight*t.inner).map f := congrArg (fun X => X.map f) t.full_decomposition
      _ = _ := by simp [Matrix.map_mul,Matrix.diagonal_map (map_zero f),w]
  have heq : {h | Factors (P.map f) h}={h | Factors (Matrix.diagonal w) h} := by
    ext h
    exact hm ▸ factors_split_iff _ _ _ _ ho hi _
  exact heq ▸ hd

end WordSmith

#print axioms terms_factor
#print axioms factors_split_iff
#print axioms WordSmith.reduced_weight
#print axioms WordSmith.inner_rank

end Paper7.Filtered
