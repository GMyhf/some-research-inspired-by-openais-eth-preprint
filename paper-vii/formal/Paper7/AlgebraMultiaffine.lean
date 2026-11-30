import Paper7.AlgebraAffine
import Paper7.AlgebraDvrDigits
import Mathlib.RingTheory.LocalRing.Basic

/-! Maximal primitive monomials of arbitrary multiaffine coefficient arrays.
The array includes every squarefree monomial, including the constant term. -/

namespace Paper7.Multiaffine

universe u

open SmallBall
open scoped BigOperators

def Mask : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Mask n

instance maskFintype : (n : ℕ) → Fintype (Mask n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := maskFintype n; inferInstanceAs (Fintype (Bool × Mask n))

def Below : {n : ℕ} → Mask n → Mask n → Prop
  | 0, _, _ => True
  | _+1, p, q => (p.1=true → q.1=true) ∧ Below p.2 q.2

theorem below_refl {n : ℕ} (p : Mask n) : Below p p := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨id,ih p.2⟩

def degree : {n : ℕ} → Mask n → ℕ
  | 0, _ => 0
  | _+1, p => degree p.2+(if p.1 then 1 else 0)

theorem below_degree {n : ℕ} {p q : Mask n} (h : Below p q) : degree p≤degree q := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases p with ⟨b,p⟩;rcases q with ⟨d,q⟩
    have ht := ih h.2
    change degree p≤degree q at ht
    cases b <;> cases d
    · simpa only [degree,Bool.false_eq_true,if_false,Nat.add_zero] using ht
    · simpa only [degree,Bool.false_eq_true,if_false,if_true,Nat.add_zero] using
        ht.trans (Nat.le_succ _)
    · have he := h.1 rfl;cases he
    · simpa only [degree,if_true] using Nat.add_le_add_right ht 1

theorem below_eq_of_degree {n : ℕ} {p q : Mask n} (h : Below p q)
    (hd : degree p=degree q) : p=q := by
  induction n with
  | zero => cases p;cases q;rfl
  | succ n ih =>
    rcases p with ⟨b,p⟩;rcases q with ⟨d,q⟩
    have ht := below_degree h.2
    change degree p≤degree q at ht
    cases b <;> cases d
    · exact congrArg (Prod.mk false) (ih h.2 (by simpa [degree] using hd))
    · change degree p=degree q+1 at hd
      omega
    · have he := h.1 rfl;cases he
    · exact congrArg (Prod.mk true) (ih h.2 (by simpa [degree] using hd))


abbrev Points (S : Type u) (n : ℕ) := Inputs.{u,0} S (List.replicate n 1)

def value {S R : Type*} [CommRing R] (φ : S → R) :
    (n : ℕ) → (Mask n → R) → Points S n → R
  | 0, c, _ => c ()
  | n+1, c, (y,x) => φ (y 0)*value φ n (fun q => c (true,q)) x+
      value φ n (fun q => c (false,q)) x

def factor {S R : Type*} [Monoid R] (φ : S → R) :
    {n : ℕ} → Mask n → Points S n → R
  | 0, _, _ => 1
  | _+1, p, (y,x) => (if p.1 then φ (y 0) else 1)*factor φ p.2 x

def PrimitiveAt {R : Type*} [CommRing R] {n : ℕ} (c : Mask n → R) (p : Mask n) : Prop :=
  IsUnit (c p) ∧ ∀ q, Below p q → p≠q → ¬IsUnit (c q)

theorem primitive_exists {R : Type*} [CommRing R] {n : ℕ} (c : Mask n → R)
    (h : ∃ p, IsUnit (c p)) : ∃ p, PrimitiveAt c p := by
  classical
  let U := Finset.univ.filter (fun p=>IsUnit (c p))
  have hU : U.Nonempty := by obtain ⟨p,hp⟩:=h;exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨p,hp,hmax⟩ := U.exists_max_image degree hU
  refine ⟨p,(Finset.mem_filter.mp hp).2,?_⟩
  intro q hq hn hu
  have bound := hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  exact hn (below_eq_of_degree hq (Nat.le_antisymm (below_degree hq) bound))


theorem value_add {S R : Type*} [CommRing R] (φ : S → R) (n : ℕ)
    (a b : Mask n → R) (x : Points S n) :
    value φ n (fun q => a q+b q) x=value φ n a x+value φ n b x := by
  induction n with
  | zero => rfl
  | succ n ih => rcases x with ⟨y,x⟩; simp only [value,ih];ring

theorem value_scale {S R : Type*} [CommRing R] (φ : S → R) (n : ℕ)
    (a : Mask n → R) (r : R) (x : Points S n) :
    value φ n (fun q => r*a q) x=r*value φ n a x := by
  induction n with
  | zero => rfl
  | succ n ih => rcases x with ⟨y,x⟩; simp only [value,ih];ring

theorem value_map {S R C : Type*} [CommRing R] [CommRing C] (f : R →+* C)
    (φ : S → R) (n : ℕ) (c : Mask n → R) (x : Points S n) :
    f (value φ n c x)=value (fun z=>f (φ z)) n (fun q=>f (c q)) x := by
  induction n with
  | zero => rfl
  | succ n ih => rcases x with ⟨y,x⟩;simp only [value,map_add,map_mul,ih]

theorem value_sub {S R : Type*} [CommRing R] (φ : S → R) (n : ℕ)
    (a b : Mask n → R) (x : Points S n) :
    value φ n (fun q=>a q-b q) x=value φ n a x-value φ n b x := by
  induction n with
  | zero => rfl
  | succ n ih => rcases x with ⟨y,x⟩;simp only [value,ih];ring

theorem value_dilate {S R : Type*} [CommRing R] (φ : S → R) (n : ℕ)
    (c : Mask n → R) (r : R) (x : Points S n) :
    value (fun z=>r*φ z) n c x=value φ n (fun q=>r^(degree q)*c q) x := by
  induction n with
  | zero => simp [value,degree]
  | succ n ih =>
    rcases x with ⟨y,x⟩
    change r*φ (y 0)*value (fun z=>r*φ z) n (fun q=>c (true,q)) x+
        value (fun z=>r*φ z) n (fun q=>c (false,q)) x =
      φ (y 0)*value φ n (fun q=>r^(degree q+1)*c (true,q)) x+
        value φ n (fun q=>r^(degree q)*c (false,q)) x
    rw [ih,ih]
    have ht : (fun q=>r^(degree q+1)*c (true,q))=
        (fun q=>r*(r^(degree q)*c (true,q))) := by
      funext q;rw [pow_succ];ring
    rw [ht,value_scale]
    ring

private theorem unit_add_nonunit {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (ha : IsUnit a) (hb : ¬IsUnit b) : IsUnit (a+b) := by
  by_contra hn
  have h := IsLocalRing.nonunits_add hn (show ¬IsUnit (-b) from by simpa using hb)
  apply h
  simpa using ha

theorem derivative_primitive {R : Type*} [CommRing R] {n : ℕ}
    (c : Mask (n+1) → R) (p : Mask n) (h : PrimitiveAt c (true,p)) :
    PrimitiveAt (fun q => c (true,q)) p := by
  refine ⟨h.1,fun q hq hn => h.2 (true,q) ⟨fun _=>rfl,hq⟩ ?_⟩
  exact fun e => hn (congrArg Prod.snd e)

theorem freeze_primitive {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (c : Mask (n+1) → R) (p : Mask n) (h : PrimitiveAt c (false,p)) (z : R) :
    PrimitiveAt (fun q => z*c (true,q)+c (false,q)) p := by
  have ht : ¬IsUnit (c (true,p)) := h.2 (true,p) ⟨by simp,below_refl p⟩
    (fun e=>by cases congrArg Prod.fst e)
  refine ⟨?_,?_⟩
  · change IsUnit (z*c (true,p)+c (false,p))
    rw [add_comm]
    exact unit_add_nonunit h.1 (fun hu => ht (isUnit_of_mul_isUnit_right hu))
  · intro q hq hn
    apply IsLocalRing.nonunits_add
    · intro hu
      exact h.2 (true,q) ⟨by simp,hq⟩ (fun e=>by cases congrArg Prod.fst e)
        (isUnit_of_mul_isUnit_right hu)
    · exact h.2 (false,q) ⟨by simp,hq⟩ (fun e=>hn (congrArg Prod.snd e))

/-- The unused variables are averaged with their true full multiplicity.
The selected support need not have maximum ordinary degree. -/
theorem maximal_product {S R : Type*} [CommRing S] [Fintype S]
    [CommRing R] [IsLocalRing R] (φ : S →+* R) (n : ℕ)
    (c : Mask n → R) (p : Mask n) (hc : PrimitiveAt c p) (I : Ideal R) :
    mass (fun x => value φ n c x∈I)≤mass (fun x => factor φ p x∈I) := by
  classical
  induction n generalizing I with
  | zero =>
    cases p
    have hmem : c ()∈I ↔ (1:R)∈I := by
      simpa using I.unit_mul_mem_iff_mem (x:=1) hc.1
    simp only [value,factor,hmem]
    exact le_rfl
  | succ n ih =>
    rcases p with ⟨b,p⟩
    cases b
    · change (∑y : (Fin 1→S) × Points S n, mark (_∈I))≤
        ∑y : (Fin 1→S) × Points S n, mark (_∈I)
      simp only [value,factor,Bool.false_eq_true,if_false,one_mul,Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro y _
      have hh := ih (fun q=>φ (y 0)*c (true,q)+c (false,q)) p
        (freeze_primitive c p hc (φ (y 0))) I
      simpa only [value_add,value_scale] using hh
    · change (∑y : (Fin 1→S) × Points S n, mark (_∈I))≤
        ∑y : (Fin 1→S) × Points S n, mark (_∈I)
      simp only [value,factor,if_true,Fintype.sum_prod_type]
      calc
        _ = ∑x : Points S n,∑y : Fin 1→S,
            mark (φ (y 0)*value φ n (fun q=>c (true,q)) x+
              value φ n (fun q=>c (false,q)) x∈I) := Finset.sum_comm
        _ ≤ ∑x : Points S n,∑y : Fin 1→S,
            mark (φ (y 0)*value φ n (fun q=>c (true,q)) x∈I) := by
          apply Finset.sum_le_sum
          intro x _
          simpa only [Fin.sum_univ_one] using affine_slot_kernel φ
            (fun _ : Fin 1=>value φ n (fun q=>c (true,q)) x)
            (value φ n (fun q=>c (false,q)) x) 0 I
        _ = ∑y : Fin 1→S,∑x : Points S n,
            mark (φ (y 0)*value φ n (fun q=>c (true,q)) x∈I) := Finset.sum_comm
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro y _
          exact ih (fun q=>c (true,q)) p (derivative_primitive c p hc)
            (Submodule.comap (LinearMap.mulLeft R (φ (y 0))) I)

#print axioms freeze_primitive
#print axioms maximal_product

end Paper7.Multiaffine
