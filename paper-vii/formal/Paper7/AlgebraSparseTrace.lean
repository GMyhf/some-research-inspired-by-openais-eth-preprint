import Paper7.AlgebraFractionalErrors

/-! The one-trace sparse grid and its exact universal precision threshold. -/

namespace Paper7.SmallBall

open scoped BigOperators

def hot (R : Type*) [Zero R] [One R] : (ms : List ℕ) → Indices ms → Inputs R ms
  | [], _ => PUnit.unit
  | _::ms, (i,j) => (fun k => if k=i then 1 else 0,hot R ms j)

theorem eval_hot {R : Type*} [CommRing R] (ms : List ℕ) (p : Indices ms) (c : Indices ms → R) :
    eval id ms c (hot R ms p) = c p := by
  induction ms with
  | nil => cases p; rfl
  | cons m ms ih =>
    rcases p with ⟨i,j⟩
    simp [hot,eval,ite_mul,ih]

variable {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDiscreteValuationRing A] in
/-- Exactly one nonzero sample per slot uniquely isolates each fraction-field coefficient. -/
theorem one_trace_sparse {π : A} (hπ : Irreducible π) (ms : List ℕ) (b h pr : ℕ)
    (hp : b*ms.length+h ≤ pr) (c : Indices ms → K)
    (correct : ∀ p, DivAt π pr (eval (fun z : K => algebraMap A K (π^b)*z) ms c (hot K ms p))) :
    ∀ p, DivAt π h (c p) := by
  intro p
  have hh := divAt_mono hp (correct p)
  change DivAt π _ (eval (fun z : K => algebraMap A K (π^b)*id z) ms c (hot K ms p)) at hh
  rw [eval_dilate,eval_hot,← map_pow,← pow_mul] at hh
  obtain ⟨u,hu⟩ := hh
  refine ⟨u,?_⟩
  apply mul_left_cancel₀ ((IsFractionRing.injective A K).ne (pow_ne_zero (b*ms.length) hπ.ne_zero) |>.trans_eq (map_zero _))
  rw [hu,pow_add,mul_assoc,map_mul]

/-- An explicit perturbation in one coefficient is invisible throughout
the integral scaled ball at one digit less than the sufficient precision. -/
theorem one_trace_sparse_sharp {π : A} (hπ : Irreducible π) (ms : List ℕ) (p : Indices ms)
    (b k : ℕ) : ∃ c : Indices ms → K, ¬DivAt π (k+1) (c p) ∧
      ∀ x : Inputs A ms, DivAt π (b*ms.length+k)
        (eval (fun z : A => algebraMap A K (π^b*z)) ms c x) := by
  classical
  let d (i : Indices ms) : A := if i=p then 1 else 0
  let c (i : Indices ms) := algebraMap A K (π^k*d i)
  refine ⟨c,?_,?_⟩
  · rintro ⟨u,hu⟩
    have hd : π^(k+1) ∣ π^k := ⟨u,by
      apply IsFractionRing.injective A K
      simpa only [c,d,ite_true,mul_one] using hu⟩
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd,hπ.addVal_pow,hπ.addVal_pow] at hd
    exact (not_le_of_gt (Nat.lt_succ_self k)) (by exact_mod_cast hd)
  · intro x
    refine ⟨eval id ms d x,?_⟩
    rw [← map_eval (algebraMap A K) (fun z => π^b*z) ms (fun i => π^k*d i)]
    change algebraMap A K (eval (fun z => π^b*id z) ms (fun i => π^k*d i) x) = _
    rw [eval_dilate,eval_scalar,← pow_mul,pow_add,mul_assoc]

#print axioms eval_hot
#print axioms one_trace_sparse
#print axioms one_trace_sparse_sharp

end Paper7.SmallBall
