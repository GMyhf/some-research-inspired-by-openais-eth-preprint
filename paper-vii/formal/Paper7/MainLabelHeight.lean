import Paper7.MainLabelGenerator

/-! The actual conditional collision scores admit one integer denominator
under every partial fixing. Numerator bounds count the genuine local
Boolean tests, including at repeated endpoint keys. -/

namespace Paper7.MainLayout
open scoped BigOperators
open MainAverage MainConditional

variable {J K:Type} [DecidableEq J] [Fintype K] [Nonempty K]

noncomputable def hits (term:Term J K) (p:State J K) : ℕ :=
  (Finset.univ.filter (fun x:term.scope→K => term.eval (overlay p term.scope x)≠0)).card

omit [Nonempty K] in
theorem hits_bound (term:Term J K) (p:State J K) :
    hits term p≤Fintype.card K^term.scope.card := by
  simpa [hits] using Finset.card_le_univ (Finset.univ.filter
    (fun x:term.scope→K => term.eval (overlay p term.scope x)≠0))

omit [Nonempty K] in
theorem term_fraction (term:Term J K) (p:State J K) (d:ℕ)
    (price:∀x,term.eval x=indicator (term.eval x≠0)/(d:ℚ)) :
    term.conditional p=(hits term p:ℚ)/((Fintype.card K:ℚ)^term.scope.card*d) := by
  let w := fun x:term.scope→K => term.eval (overlay p term.scope x)
  have value (x:term.scope→K) : w x=indicator (w x≠0)/(d:ℚ) := price _
  have count : ∑x, indicator (w x≠0)=(hits term p:ℚ) := by
    rw [sum_indicator_card]
    simp only [Fintype.card_subtype,w,hits]
  change (∑x,w x)/(Fintype.card (term.scope→K):ℚ)=_
  conv_lhs => enter [1,2,x]; rw [value x]
  rw [←Finset.sum_div,count]
  simp only [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  ring

variable {T A V F I:Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
variable [Inhabited A] [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype I]

def price (M N:ℕ) : Tests I T V→ℕ := Sum.elim (fun _ => M) (fun _ => N)
def otherPrice (M N:ℕ) : Tests I T V→ℕ := Sum.elim (fun _ => N) (fun _ => M)

omit [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype I] in
theorem complementary (M N:ℕ) (e:Tests I T V) : price M N e*otherPrice M N e=M*N := by
  cases e <;> simp [price,otherPrice,Nat.mul_comm]

private theorem sample_value (P:Prop) [Decidable P] (d:ℚ) :
    indicator P/d=indicator (indicator P/d≠0)/d := by
  by_cases h:P
  · simp only [indicator,if_pos h]
    by_cases nz:d=0
    · simp [nz]
    · rw [if_pos (div_ne_zero one_ne_zero nz)]
  · simp [indicator,h]

omit [DecidableEq T] [Fintype A] [Inhabited A] [Fintype F] in
private theorem test_price (v:I→V) (f:I→F) (b w:ℕ) (e:Tests I T V)
    (x:(tests (T := T) (A := A) v f b w e).scope→T→A) :
    (tests v f b w e).eval x=indicator ((tests v f b w e).eval x≠0)/
      (price (Fintype.card I*(b+w)) (Fintype.card T*Fintype.card V) e:ℚ) := by
  rcases e with ⟨i,j⟩|⟨t,i,j⟩
  · simp only [price,Sum.elim_inl,tests,incidenceTest,Nat.cast_mul]
    exact sample_value _ _
  · simp only [price,Sum.elim_inr,tests,variableTest,Nat.cast_mul]
    exact sample_value _ _

noncomputable def numerator (v:I→V) (f:I→F) (b w:ℕ) (p:State (Keys V F) (T→A)) : ℕ :=
  ∑e:Tests I T V,hits (tests v f b w e) p*(Fintype.card (T→A))^(4-(tests (A := A) v f b w e).scope.card)*
    otherPrice (Fintype.card I*(b+w)) (Fintype.card T*Fintype.card V) e

omit [Fintype F] in
theorem common_denominator [Nonempty T] [Nonempty I] [Nonempty V] (v:I→V) (f:I→F) (b w:ℕ)
    (bw:0<b+w) (p:State (Keys V F) (T→A)) :
    cost (tests v f b w) p=(numerator v f b w p:ℚ)/
      ((Fintype.card (T→A):ℚ)^4*(Fintype.card I*(b+w:ℕ))*(Fintype.card T*Fintype.card V)) := by
  let M := Fintype.card I*(b+w)
  let N := Fintype.card T*Fintype.card V
  let K := Fintype.card (T→A)
  have m0 : 0<M := Nat.mul_pos Fintype.card_pos bw
  have n0 : 0<N := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have k0 : 0<K := Fintype.card_pos
  have denom : (Fintype.card (T→A):ℚ)^4*(Fintype.card I*(b+w:ℕ))*(Fintype.card T*Fintype.card V) =
      ((K^4*M*N:ℕ):ℚ) := by dsimp [K,M,N]; push_cast; ring
  rw [denom]
  unfold cost numerator
  rw [Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  let z := tests (A := A) v f b w e
  let d := z.scope.card
  have bound : d≤4 := tests_arity v f b w e
  have card : K^d*K^(4-d)=K^4 := by rw [←pow_add,Nat.add_sub_of_le bound]
  have comp := complementary M N e
  have pos : 0 < price M N e*otherPrice M N e := comp ▸ Nat.mul_pos m0 n0
  have left : 0<price M N e := Nat.pos_of_mul_pos_right pos
  rw [term_fraction _ _ (price M N e) (test_price v f b w e)]
  change (hits z p:ℚ)/((K:ℚ)^d*price M N e)=
    ((hits z p*K^(4-d)*otherPrice M N e:ℕ):ℚ)/(↑(K^4*M*N):ℚ)
  have eq : K^4*M*N=K^d*price M N e*(K^(4-d)*otherPrice M N e) := by
    calc
      _ = (K^d*K^(4-d))*(price M N e*otherPrice M N e) := by rw [card,comp,Nat.mul_assoc]
      _ = _ := by ring
  rw [eq]
  push_cast
  have other : 0<otherPrice M N e := Nat.pos_of_mul_pos_left pos
  have knz : (K:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt k0
  have pnz : (price M N e:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt left
  have onz : (otherPrice M N e:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt other
  field_simp

omit [Inhabited A] [Fintype F] in
theorem numerator_bound (v:I→V) (f:I→F) (b w:ℕ) (p:State (Keys V F) (T→A)) :
    numerator v f b w p≤Fintype.card (Tests I T V)*(Fintype.card (T→A)^4*
      (Fintype.card I*(b+w)+Fintype.card T*Fintype.card V)) := by
  let k := Fintype.card (T→A)
  let M := Fintype.card I*(b+w)
  let N := Fintype.card T*Fintype.card V
  have one (e:Tests I T V) : hits (tests v f b w e) p*k^(4-(tests (A := A) v f b w e).scope.card)*
      otherPrice M N e≤k^4*(M+N) := by
    let z := tests (A := A) v f b w e
    have a := hits_bound z p
    have d := tests_arity (A := A) v f b w e
    have less : otherPrice M N e≤M+N := by cases e <;> simp [otherPrice]
    apply Nat.mul_le_mul _ less
    calc
      _ ≤ k^z.scope.card*k^(4-z.scope.card) := Nat.mul_le_mul_right _ a
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le d]
  simpa [numerator,k,M,N] using Finset.sum_le_sum (s := Finset.univ) (fun e _ => one e)

end Paper7.MainLayout

#print axioms Paper7.MainLayout.common_denominator
#print axioms Paper7.MainLayout.numerator_bound
