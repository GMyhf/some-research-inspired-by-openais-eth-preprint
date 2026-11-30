import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Fin

/-! Sharp product extremizer on a finite ring digit grid. The target can
contain more coefficient directions than the grid. The proof compares true
kernels of the linear map in each slot and then iterates on colon ideals. -/

namespace Paper7.SmallBall

open scoped BigOperators

noncomputable def mark (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0

private theorem marked (p : Prop) [Decidable p] : mark p = if p then 1 else 0 := by
  classical
  by_cases h : p <;> simp [mark,h]

noncomputable def mass {X : Type*} [Fintype X] (P : X → Prop) : ℕ := ∑ x, mark (P x)

theorem mass_card {X : Type*} [Fintype X] (P : X → Prop) :
    mass P = Nat.card {x // P x} := by
  classical
  simp only [mass,marked,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]

theorem mass_mono {X : Type*} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    mass P ≤ mass Q := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x
  · simp [marked,hp,h _ hp]
  · simp [marked,hp]

private theorem card_ker_antitone {G T : Type*} [AddCommGroup G] [AddCommGroup T]
    [Fintype G] (f g : G →+ T) (h : g.range ≤ f.range) :
    Nat.card f.ker ≤ Nat.card g.ker := by
  haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  haveI : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  have hc := Nat.card_le_card_of_injective (fun x : g.range => (⟨x.1,h x.2⟩ : f.range))
    (fun _ _ hxy => Subtype.ext (congrArg (fun x : f.range => x.1) hxy))
  have count (k : G →+ T) : Nat.card G = Nat.card k.range * Nat.card k.ker := by
    rw [k.ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange k).toEquiv]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := g.range))
  exact (Nat.mul_le_mul_right _ hc).trans ((count f).symm.trans (count g)).le

/-- Slot deletion uses the actual map into R/I. Restricting the input to
its pivot coordinate embeds the pivot image into the full image. -/
theorem one_slot_kernel {S R : Type*} [CommRing S] [CommRing R] [Fintype S]
    {m : ℕ} (φ : S →+* R) (a : Fin m → R) (p : Fin m) (I : Ideal R) :
    mass (fun y : Fin m → S => (∑ i, φ (y i)*a i) ∈ I) ≤
      mass (fun y : Fin m → S => φ (y p)*a p ∈ I) := by
  classical
  let f : (Fin m → S) →+ R := {
    toFun y := ∑ i, φ (y i)*a i
    map_zero' := by simp
    map_add' x y := by simp [add_mul,Finset.sum_add_distrib] }
  let g : (Fin m → S) →+ R := {
    toFun y := φ (y p)*a p
    map_zero' := by simp
    map_add' x y := by simp [add_mul] }
  let q := (Ideal.Quotient.mk I).toAddMonoidHom
  have hle : (q.comp g).range ≤ (q.comp f).range := by
    rintro _ ⟨y,rfl⟩
    refine ⟨Pi.single p (y p),?_⟩
    change q (∑ i, φ ((Pi.single p (y p) : Fin m → S) i)*a i) = q (φ (y p)*a p)
    congr 1
    simp [Pi.single_apply,ite_mul,apply_ite]
  have hk := card_ker_antitone (q.comp f) (q.comp g) hle
  rw [mass_card,mass_card]
  change Nat.card {y : Fin m → S // Ideal.Quotient.mk I (∑ i,φ (y i)*a i) = 0} ≤
    Nat.card {y : Fin m → S // Ideal.Quotient.mk I (φ (y p)*a p) = 0} at hk
  simpa only [Ideal.Quotient.eq_zero_iff_mem] using hk

def Inputs (S : Type*) : List ℕ → Type _
  | [] => PUnit
  | m::ms => (Fin m → S) × Inputs S ms

def Indices : List ℕ → Type
  | [] => Unit
  | m::ms => Fin m × Indices ms

instance inputsFintype (S : Type*) [Fintype S] : (ms : List ℕ) → Fintype (Inputs S ms)
  | [] => inferInstanceAs (Fintype PUnit)
  | m::ms =>
    letI := inputsFintype S ms
    inferInstanceAs (Fintype ((Fin m → S) × Inputs S ms))

def eval {S R : Type*} [CommRing R] (φ : S → R) :
    (ms : List ℕ) → (Indices ms → R) → Inputs S ms → R
  | [], c, _ => c ()
  | m::ms, c, (y,x) => ∑ i : Fin m, φ (y i)*eval φ ms (fun j => c (i,j)) x

def pivotProduct {S R : Type*} [Monoid R] (φ : S → R) :
    (ms : List ℕ) → Indices ms → Inputs S ms → R
  | [], _, _ => 1
  | _::ms, (i,j), (y,x) => φ (y i)*pivotProduct φ ms j x

/-- For any ideal, every homogeneous slot polynomial is dominated by
the single pivot monomial with its actual coefficient. No assumption on
its valuation, the ideal, or the coefficient extension is needed. -/
theorem product_extremizer {S R : Type*} [CommRing S] [CommRing R] [Fintype S]
    (φ : S →+* R) (ms : List ℕ) (c : Indices ms → R) (p : Indices ms) (I : Ideal R) :
    mass (fun x => eval φ ms c x ∈ I) ≤
      mass (fun x => pivotProduct φ ms p x * c p ∈ I) := by
  classical
  induction ms generalizing I with
  | nil =>
    cases p
    simp only [eval,pivotProduct,one_mul]
    exact le_rfl
  | cons m ms ih =>
    rcases p with ⟨i,j⟩
    let a (x : Inputs S ms) (k : Fin m) := eval φ ms (fun u => c (k,u)) x
    change (∑ v : (Fin m → S) × Inputs S ms, mark ((∑ k,φ (v.1 k)*a v.2 k) ∈ I)) ≤
      ∑ v : (Fin m → S) × Inputs S ms, mark (φ (v.1 i)*pivotProduct φ ms j v.2*c (i,j) ∈ I)
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ x : Inputs S ms, ∑ y : Fin m → S, mark ((∑ k,φ (y k)*a x k) ∈ I) :=
        Finset.sum_comm
      _ ≤ ∑ x : Inputs S ms, ∑ y : Fin m → S, mark (φ (y i)*a x i ∈ I) :=
        Finset.sum_le_sum (fun x _ => one_slot_kernel φ (a x) i I)
      _ = ∑ y : Fin m → S, ∑ x : Inputs S ms, mark (φ (y i)*a x i ∈ I) :=
        Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        let J : Ideal R := Submodule.comap (LinearMap.mulLeft R (φ (y i))) I
        have hr := ih (fun u => c (i,u)) j J
        change (∑ x, mark (φ (y i)*a x i ∈ I)) ≤ ∑ x, mark (φ (y i)*(pivotProduct φ ms j x*c (i,j)) ∈ I) at hr
        simpa only [mul_assoc] using hr

#print axioms mass_card
#print axioms mass_mono
#print axioms one_slot_kernel
#print axioms product_extremizer

end Paper7.SmallBall
