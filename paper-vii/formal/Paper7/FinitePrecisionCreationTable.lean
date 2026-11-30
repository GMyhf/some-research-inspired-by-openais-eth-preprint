import Paper7.FinitePrecisionCreationTerminal

/-! Source N10's actual selected P5 entries, their integral affine
baseline, and the sharp terminal exponent attained in column one. -/

namespace Paper7.CreationPrice

open FinitePrecision CanonicalLift MvPolynomial
open scoped Classical BigOperators

def table (t b : ℕ) (j : Fin (q t)) (x : UnaryBox (q t)) : ℤ :=
  raw t b (selected t (x ())) (selected t j)

def wrap (t : ℕ) (j : Fin (q t)) (x : UnaryBox (q t)) : ℤ :=
  if q t≤(x ()).val+j.val then 1 else 0

noncomputable def affine (t b : ℕ) (j : Fin (q t)) : MvPolynomial Unit ℤ :=
  C ((2:ℤ)^beta t b)*(1+C (a t:ℤ)*(X ()+C (j.val:ℤ)))

theorem scale_wrap (t b : ℕ) : (2:ℤ)^beta t b*(a t:ℤ)*(q t:ℤ)=2^creation t b := by
  have ar : (a t:ℤ)=2*2^t := by simp [a,q]
  have qr : (q t:ℤ)=2^t := by simp [q]
  rw [ar,qr]
  calc
    (2:ℤ)^beta t b*(2*2^t)*2^t = (2:ℤ)^(beta t b+1+t+t) := by simp only [pow_add,pow_one];ring
    _ = _ := by congr 1;unfold beta creation;omega

theorem decomposition (t b : ℕ) (j : Fin (q t)) (x : UnaryBox (q t)) :
    table t b j x=eval (fun i=>((x i).val : ℤ)) (affine t b j)-2^creation t b*wrap t j x := by
  rw [table,selected_raw]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    affine,map_mul,map_add,map_one,eval_C,eval_X]
  have ix : (x ()).val<q t := (x ()).isLt
  have jx : j.val<q t := j.isLt
  by_cases cross : q t≤(x ()).val+j.val
  · rw [wrap,if_pos cross,Nat.mod_eq_sub_mod cross,Nat.mod_eq_of_lt (by omega),Nat.cast_sub cross,Nat.cast_add]
    rw [←scale_wrap]
    ring
  · rw [wrap,if_neg cross,Nat.mod_eq_of_lt (by omega),Nat.cast_add]
    ring

theorem price_reduction (t b : ℕ) (j : Fin (q t)) :
    terminalPrice (creation t b+1) (table t b j)=
      terminalPrice (creation t b+1) (fun x=>(2:ℤ)^creation t b*wrap t j x) := by
  have eq : table t b j=(fun x=>-((2:ℤ)^creation t b*wrap t j x)+eval (fun i=>((x i).val : ℤ)) (affine t b j)) := by
    funext x;rw [decomposition];ring
  rw [eq,price_translate,price_neg]

theorem all_columns (t b : ℕ) (j : Fin (q t)) :
    terminalPrice (creation t b+1) (table t b j)≤factOrder (q t-1)-creation t b := by
  rw [price_reduction]
  exact scaled_price_le _ _ _

theorem factorial_before_power (t : ℕ) : factOrder (2^t-1)=2^t-1-t := by
  have pos : 0<(2:ℕ)^t := by positivity
  have eq : (2^t:ℕ).factorial=2^t*(2^t-1).factorial := by
    conv_lhs=>rw [←Nat.sub_one_add_one_eq_of_pos pos,Nat.factorial_succ]
    rw [Nat.sub_one_add_one_eq_of_pos pos]
  have val := factorial_valuation_two_power t
  rw [eq,Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two] at val
  unfold factOrder
  omega

def columnOne (t : ℕ) (positive : 1≤t) : Fin (q t) :=
  ⟨1,Nat.one_lt_two_pow (by omega)⟩

def lastIndex (t : ℕ) : UnaryBox (q t) := fun _=>⟨q t-1,by have := Nat.two_pow_pos t;change 2^t-1<2^t;omega⟩

theorem endpoint_binomial (t : ℕ) (positive : 1≤t) (x : UnaryBox (q t)) :
    wrap t (columnOne t positive) x=∏i : Unit,binomial (x i) (lastIndex t i) := by
  rw [Fintype.prod_unique]
  change (if q t≤(x ()).val+1 then (1:ℤ) else 0)=((x ()).val.choose (q t-1):ℤ)
  have small : (x ()).val<q t := (x ()).isLt
  by_cases yes : q t≤(x ()).val+1
  · have same : (x ()).val=q t-1 := by omega
    rw [if_pos yes,same,Nat.choose_self,Nat.cast_one]
  · rw [if_neg yes,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem column_one (t b : ℕ) (positive : 1≤t) :
    terminalPrice (creation t b+1) (table t b (columnOne t positive))=
      (2^t-1-t)-creation t b := by
  rw [price_reduction]
  have eq : (fun x : UnaryBox (q t)=>(2:ℤ)^creation t b*wrap t (columnOne t positive) x)=
      (fun x : UnaryBox (q t)=>(2:ℤ)^creation t b*∏i,binomial (x i) (lastIndex t i)) := by
    funext x;rw [endpoint_binomial]
  rw [eq,scaled_binomial_price]
  simp only [factorialWeight,Fintype.prod_unique,lastIndex]
  exact congrArg (fun n=>n-creation t b) (factorial_before_power t)

theorem terminal_exact (t b a₀ : ℕ) (positive : 1≤t) :
    (∀j : Fin (q t),WordTerminal (creation t b+1) a₀ (table t b j)) ↔
      2^t-1-t-creation t b≤a₀ := by
  constructor
  · intro all
    have h := (terminal_iff_price_le _ _ _).mp
      ((wordTerminal_iff_terminal _ _ _).mp (all (columnOne t positive)))
    simpa only [column_one] using h
  · intro price j
    apply (wordTerminal_iff_terminal _ _ _).mpr
    apply (terminal_iff_price_le _ _ _).mpr
    apply (all_columns t b j).trans
    simpa only [q,factorial_before_power] using price

#print axioms decomposition
#print axioms factorial_before_power
#print axioms column_one
#print axioms terminal_exact

end Paper7.CreationPrice
