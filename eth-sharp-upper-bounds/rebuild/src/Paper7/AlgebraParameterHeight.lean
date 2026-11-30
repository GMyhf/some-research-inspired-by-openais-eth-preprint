import Paper7.AlgebraCircuitTopology

/-! Sharp elementary height control of every substitution-matrix entry.
Positive and negative formal monomial sums are carried separately; evaluating
their natural coefficients and all variables at one bounds the sum of their
absolute coefficients without assuming any circuit degree bound. -/

namespace Paper7.NativeHeight

open NativeTopology BalancedFactors Finset MvPolynomial
open scoped BigOperators

variable {A R : Type} [CommSemiring A] [CommRing R]

def Bound (φ : A →+* R) (mass : A →+* ℕ) (x : R) (B : ℕ) : Prop :=
  ∃a b : A,x=φ a-φ b ∧ mass a+mass b≤B

theorem positive (φ : A →+* R) (mass : A →+* ℕ) (a : A) : Bound φ mass (φ a) (mass a) :=
  ⟨a,0,by simp,by simp⟩

theorem mono {φ : A →+* R} {mass : A →+* ℕ} {x : R} {B B' : ℕ} (h : Bound φ mass x B) (hh : B≤B') :
    Bound φ mass x B' := by obtain ⟨a,b,he,hb⟩ := h; exact ⟨a,b,he,hb.trans hh⟩

theorem add {φ : A →+* R} {mass : A →+* ℕ} {x y : R} {m n : ℕ}
    (hx : Bound φ mass x m) (hy : Bound φ mass y n) : Bound φ mass (x+y) (m+n) := by
  obtain ⟨a,b,rfl,ha⟩ := hx; obtain ⟨c,d,rfl,hc⟩ := hy
  exact ⟨a+c,b+d,by simp only [map_add]; ring,by simp only [map_add]; omega⟩

theorem sub {φ : A →+* R} {mass : A →+* ℕ} {x y : R} {m n : ℕ}
    (hx : Bound φ mass x m) (hy : Bound φ mass y n) : Bound φ mass (x-y) (m+n) := by
  obtain ⟨a,b,rfl,ha⟩ := hx; obtain ⟨c,d,rfl,hc⟩ := hy
  exact ⟨a+d,b+c,by simp only [map_add]; ring,by simp only [map_add]; omega⟩

theorem mul {φ : A →+* R} {mass : A →+* ℕ} {x y : R} {m n : ℕ}
    (hx : Bound φ mass x m) (hy : Bound φ mass y n) : Bound φ mass (x*y) (m*n) := by
  obtain ⟨a,b,rfl,ha⟩ := hx; obtain ⟨c,d,rfl,hc⟩ := hy
  refine ⟨a*c+b*d,a*d+b*c,by simp only [map_mul,map_add]; ring,?_⟩
  simp only [map_mul,map_add]; nlinarith [Nat.mul_le_mul ha hc]

theorem pow {φ : A →+* R} {mass : A →+* ℕ} {x : R} {B : ℕ}
    (hx : Bound φ mass x B) (n : ℕ) : Bound φ mass (x^n) (B^n) := by
  induction n with
  | zero => simpa using positive φ mass 1
  | succ n ih => simpa [pow_succ] using mul ih hx

theorem prod {φ : A →+* R} {mass : A →+* ℕ} {I : Type} (u : Finset I) (x : I→R) (B : I→ℕ)
    (bound : ∀i∈u,Bound φ mass (x i) (B i)) : Bound φ mass (∏i∈u,x i) (∏i∈u,B i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using positive φ mass 1
  | insert i u hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul (bound _ (mem_insert_self _ _)) (ih (fun j hj => bound _ (mem_insert_of_mem hj)))

def height (n : ℕ) := 2^(2^n)

private theorem binary {φ : A →+* R} {mass : A →+* ℕ} {x y : R} {n : ℕ} (op : Binary)
    (hx : Bound φ mass x (height n)) (hy : Bound φ mass y (height n)) :
    Bound φ mass (op.value x y) (height (n+1)) := by
  have h : 2≤height n := Nat.le_self_pow (by positivity : (2:ℕ)^n≠0) 2
  have hh : height (n+1)=height n*height n := by simp only [height,pow_succ (2:ℕ) n,Nat.mul_two,pow_add]
  rw [hh]; cases op with
  | add => exact mono (add hx hy) (by nlinarith)
  | sub => exact mono (sub hx hy) (by nlinarith)
  | mul => exact mul hx hy

private theorem reg_bound {m n : ℕ} {φ : A →+* R} {mass : A →+* ℕ} (x : Fin m→R)
    (P : SharedCircuit.Program (Node (Form m)) n) (t : Fin n→Bool→R)
    (hx : ∀i,Bound φ mass (x i) 1) (ht : ∀i b,Bound φ mass (t i b) 1) (i : Fin n) :
    Bound φ mass (registers x P t i) (height n) := by
  induction P with
  | empty => exact i.elim0
  | @push n P g ih =>
    have old := ih (fun i => t i.succ) (fun i b => ht i.succ b)
    cases i using Fin.cases with
    | succ j =>
      exact mono (old j) (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))
    | zero =>
      have read (r : Ref (Form m) n) (b : Bool) : Bound φ mass
          (r.value (Sum.elim x (fun _ => t 0 b)) (registers x P (fun i => t i.succ))) (height n) := by
        rcases r with (j|_)|j
        · exact mono (hx j) (Nat.one_le_iff_ne_zero.mpr (by dsimp [height]; positivity))
        · exact mono (ht 0 b) (Nat.one_le_iff_ne_zero.mpr (by dsimp [height]; positivity))
        · exact old j
      exact binary g.op (read g.left false) (read g.right true)

theorem run_bound {m n : ℕ} {φ : A →+* R} {mass : A →+* ℕ} (g : Shape m n) (x : Fin m→R) (t : Slot n→R)
    (hx : ∀i,Bound φ mass (x i) 1) (ht : ∀i,Bound φ mass (t i) 1) : Bound φ mass (run g x t) (height n) := by
  obtain ⟨p,out⟩ := g
  rcases out with (i|_)|i
  · exact mono (hx i) (Nat.one_le_of_lt (by dsimp [height]; positivity))
  · exact mono (ht _) (Nat.one_le_of_lt (by dsimp [height]; positivity))
  · exact reg_bound x p _ hx (fun i b => ht (.inl (i,b))) i

noncomputable def weight (I : Type) : MvPolynomial I ℕ →+* ℕ := eval (fun _ => 1)

theorem coefficient_le_weight {I : Type} (P : MvPolynomial I ℕ) (u : I→₀ℕ) :
    coeff u P ≤ weight I P := by
  classical
  have h : weight I P=∑m∈P.support,coeff m P := by
    calc
      _ = weight I (∑m∈P.support,monomial m (coeff m P)) := congrArg (weight I) P.as_sum
      _ = _ := by simp only [weight,map_sum,eval_monomial,Finsupp.prod,one_pow,Finset.prod_const_one,mul_one]
  rw [h]
  by_cases hu : u∈P.support
  · exact single_le_sum (fun _ _ => Nat.zero_le _) hu
  · simp [notMem_support_iff.mp hu]

noncomputable def intParam {m n : ℕ} (g : Shape m n) (u : Fin m→₀ℕ) : MvPolynomial (Slot n) ℤ :=
  coeff u (polynomial g (X : Slot n → MvPolynomial (Slot n) ℤ))

theorem integer_parameter {m n : ℕ} (g : Shape m n) (u : Fin m→₀ℕ) :
    map (Int.castRingHom ℚ) (intParam g u)=parameter g u := by
  let f := map (Int.castRingHom ℚ) (σ:=Slot n)
  change f (coeff u _)=_
  rw [←coeff_map]
  unfold polynomial parameter
  rw [run_natural]
  have h1 : map f ∘ (X : Fin m→MvPolynomial (Fin m) (MvPolynomial (Slot n) ℤ))=X := by funext i; simp
  have h2 : map (σ:=Fin m) f ∘ (C ∘ X)=C ∘ (X : Slot n→MvPolynomial (Slot n) ℚ) := by funext i; simp [f]
  rw [h1,h2]; rfl

theorem parameter_bound {m n : ℕ} (g : Shape m n) (u : Fin m→₀ℕ) :
    Bound (map (Nat.castRingHom ℤ)) (weight (Slot n)) (intParam g u) (height n) := by
  let I := Slot n
  let V := Fin m
  let φ := map (Nat.castRingHom ℤ) (σ:=I)
  let ψ := map φ (σ:=V)
  let W := eval₂Hom (weight I) (fun _ : V => 1)
  have hx (i : V) : Bound ψ W (X i) 1 := by simpa [ψ,W] using positive ψ W (X i)
  have ht (i : I) : Bound ψ W (C (X i)) 1 := by simpa [ψ,W,φ,weight] using positive ψ W (C (X i))
  obtain ⟨a,b,hg,hm⟩ := run_bound g X (C ∘ X) hx ht
  refine ⟨coeff u a,coeff u b,?_,?_⟩
  · change coeff u (run g _ _)=_
    rw [hg,coeff_sub,coeff_map,coeff_map]
  · have small (p : MvPolynomial V (MvPolynomial I ℕ)) : weight I (coeff u p)≤W p := by
      rw [←coeff_map]
      have hh := coefficient_le_weight (map (weight I) p) u
      apply hh.trans_eq
      simp [W,weight,eval_map]
    exact (Nat.add_le_add (small a) (small b)).trans hm

/-- Absolute height of the coefficient of an individual parameter monomial
after substituting all coordinate polynomials into one obstruction monomial. -/
theorem entry_bound {m n : ℕ} (g : Shape m n) {J : Type} (u : J→Fin m→₀ℕ)
    (a : J→₀ℕ) (t : Slot n→₀ℕ) :
    (coeff t (a.prod fun j e => (intParam g (u j))^e)).natAbs≤2^(a.degree*2^n) := by
  classical
  have h := prod a.support (fun j => (intParam g (u j))^(a j)) (fun j => (height n)^(a j))
    (fun j _ => pow (parameter_bound g (u j)) (a j))
  obtain ⟨v,w,he,hw⟩ := h
  change (coeff t (∏j∈a.support,(intParam g (u j))^(a j))).natAbs≤_
  rw [he,coeff_sub,coeff_map,coeff_map]
  have absle : (↑(coeff t v) - ↑(coeff t w) : ℤ).natAbs≤coeff t v+coeff t w :=
    (Int.natAbs_sub_le _ _).trans (by simp)
  apply absle.trans ((Nat.add_le_add (coefficient_le_weight v t) (coefficient_le_weight w t)).trans (hw.trans_eq ?_))
  rw [Finset.prod_pow_eq_pow_sum, height,←pow_mul,Nat.mul_comm]
  rfl

#print axioms run_bound
#print axioms parameter_bound
#print axioms integer_parameter
#print axioms entry_bound

end Paper7.NativeHeight
