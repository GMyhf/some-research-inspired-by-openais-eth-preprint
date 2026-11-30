import Paper7.FinitePrecisionControlledBasis

/-! An inactive record contributes zero. A selected branch is required
to divide legally only on its own actual class. Its smaller numerator
width suffices after padding, without an upward section in the execution. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu PromisePrecision FinitePrecision

theorem scaled_precision (q a : ℕ) (x y : Base) (e : reduce q x=reduce q y) :
    reduce (a+q) ((2:Base)^a*x)=reduce (a+q) ((2:Base)^a*y) := by
  apply sub_eq_zero.mp
  rw [←map_sub,←mul_sub]
  apply (reduce_zero_iff _ _).mpr
  rw [pow_add]
  apply mul_dvd_mul_left
  apply (reduce_zero_iff _ _).mp
  rw [map_sub,e,sub_self]

variable {I S : Type} [Fintype I] [Fintype S] (raw : I→S→Base)
  (c q a : ℕ) (b : (I→Word c)→ℕ) (caps : ∀t,b t≤a)
  (numerator : ∀t : I→Word c,S→Word (b t+q))

noncomputable def selectedClass (s:S) : I→Word c := fun i=>reduce c (raw i s)

noncomputable def paddedNumerator (s:S) : Base :=
  (2:Base)^(a-b (selectedClass raw c s))*((numerator (selectedClass raw c s) s).val : Base)

noncomputable def branchQuotient (s:S) : Base :=
  ((numerator (selectedClass raw c s) s).val/2^(b (selectedClass raw c s)) : ℕ)

include caps in
omit [Fintype I] [Fintype S] in
theorem padded_exact
    (legal : ∀t s,(∀i,reduce c (raw i s)=t i) → 2^(b t)∣(numerator t s).val) (s:S) :
    paddedNumerator raw c q a b numerator s=(2:Base)^a*branchQuotient raw c q b numerator s := by
  let t:=selectedClass raw c s
  have div : 2^(b t)*((numerator t s).val/2^(b t))=(numerator t s).val :=
    Nat.mul_div_cancel' (legal t s (fun _=>rfl))
  change (2:Base)^(a-b t)*((numerator t s).val : Base)=_
  rw [←div,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,←pow_add,Nat.sub_add_cancel (caps t)]
  rfl

include caps in
omit [Fintype I] [Fintype S] in
theorem padded_cells
    (paths : ∀t : I→Word c,∃P : MvPolynomial I Base,
      ∀s,(∀i,reduce c (raw i s)=t i) → reduce (b t+q) (eval (fun i=>raw i s) P)=numerator t s) :
    Cellwise raw c (a+q) (fun s=>reduce (a+q) (paddedNumerator raw c q a b numerator s)) := by
  intro t
  obtain ⟨P,hP⟩ := paths t
  refine ⟨C ((2:Base)^(a-b t))*P,fun s hs=>?_⟩
  have eq : selectedClass raw c s=t := funext hs
  have low : reduce (b t+q) (eval (fun i=>raw i s) P)=
      reduce (b t+q) ((numerator t s).val : Base) := by rw [hP s hs,map_natCast,ZMod.natCast_zmod_val]
  have high := scaled_precision (b t+q) (a-b t) _ _ low
  have width : a-b t+(b t+q)=a+q := by have e:=caps t;omega
  rw [width] at high
  dsimp only
  unfold paddedNumerator
  rw [eq]
  simpa only [map_mul,eval_C] using high

include caps in
omit [Fintype S] in
theorem conditional_degree
    (paths : ∀t : I→Word c,∃P : MvPolynomial I Base,
      ∀s,(∀i,reduce c (raw i s)=t i) → reduce (b t+q) (eval (fun i=>raw i s) P)=numerator t s)
    (legal : ∀t s,(∀i,reduce c (raw i s)=t i) → 2^(b t)∣(numerator t s).val)
    (hq : 0<q) :
    ∃v∈integralSpace raw (blockDegree (Fintype.card I) (a+q) c),
      ∀s,reduce q (v s)=publicShift q (b (selectedClass raw c s)) (numerator (selectedClass raw c s) s) := by
  obtain ⟨u,hu,eu⟩ := cellwise_degree raw c (a+q) (by omega)
    (padded_cells raw c q a b caps numerator paths)
  have eq : ∀s,reduce (q+a) (u s)=reduce (q+a) (scale a (branchQuotient raw c q b numerator) s) := by
    intro s
    rw [Nat.add_comm q a,eu,padded_exact raw c q a b caps numerator legal]
    rfl
  obtain ⟨v,hv,ev⟩ := quotient_degree raw _ q a hu eq
  refine ⟨v,hv,fun s=>?_⟩
  rw [ev]
  exact map_natCast (reduce q) _

#print axioms padded_exact
#print axioms conditional_degree

end Paper7.CorrelatedDegree
