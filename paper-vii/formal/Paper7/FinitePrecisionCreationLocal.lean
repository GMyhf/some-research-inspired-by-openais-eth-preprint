import Paper7.FinitePrecisionCreationTable
import Paper7.FinitePrecisionCreationLocalTools

/-! Exact local-integrality criterion for the original creation table:
the normalized maximal residue interval has length 2^(t-u), and the
last residue class of column one attains its factorial obstruction. -/

namespace Paper7.CreationPrice

open FinitePrecision CanonicalLift MvPolynomial
open scoped Classical BigOperators
noncomputable section

def chartAffine (t b u r : ℕ) (j : Fin (q t)) : MvPolynomial Unit ℤ :=
  C ((2:ℤ)^beta t b)*(1+C (a t:ℤ)*(C (r:ℤ)+C ((2:ℤ)^u)*X ()+C (j.val:ℤ)))

theorem chart_price (t b u : ℕ) (j : Fin (q t)) (r last : Unit→ℕ)
    (fits : Fits (fun _ : Unit=>q t) u r last) :
    terminalPrice (creation t b+1) (fun z=>table t b j (cellPoint u r last fits z))=
      terminalPrice (creation t b+1) (fun z=>(2:ℤ)^creation t b*wrap t j (cellPoint u r last fits z)) := by
  have eq : (fun z=>table t b j (cellPoint u r last fits z))=
      (fun z=>-((2:ℤ)^creation t b*wrap t j (cellPoint u r last fits z))+
        eval (fun i=>((z i).val : ℤ)) (chartAffine t b u (r ()) j)) := by
    funext z
    rw [decomposition]
    simp only [affine,chartAffine,map_mul,map_add,map_one,eval_C,eval_X,cellPoint,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [eq,price_translate,price_neg]

theorem local_upper (t b u : ℕ) (depth : u≤t)
    (enough : factOrder (2^(t-u)-1)≤creation t b) (j : Fin (q t)) :
    Local u (creation t b+1) (fun x=>(table t b j x : Word (creation t b+1))) := by
  intro r last fits
  obtain ⟨r₀,rfl⟩ : ∃r₀ : ℕ,r=(fun _=>r₀) := ⟨r (),by funext i;cases i;rfl⟩
  obtain ⟨n,rfl⟩ : ∃n : ℕ,last=(fun _=>n) := ⟨last (),by funext i;cases i;rfl⟩
  have size : 2^u*2^(t-u)=q t := by rw [←pow_add,Nat.add_sub_of_le depth];rfl
  have fitting : r₀+2^u*n<q t := fits ()
  have length : n<2^(t-u) := Nat.lt_of_mul_lt_mul_left (by omega : 2^u*n<2^u*2^(t-u))
  have bound := (factOrder_mono (by omega : n≤2^(t-u)-1)).trans enough
  apply (ordinary_iff_price_zero _ _).mpr
  rw [chart_price]
  have cost:=scaled_price_le (n+1) (creation t b)
    (fun z=>wrap t j (cellPoint u (fun _=>r₀) (fun _=>n) fits z))
  simp only [Nat.add_sub_cancel] at cost
  omega

theorem last_cell (t u : ℕ) (depth : u≤t) :
    Fits (fun _ : Unit=>q t) u (fun _=>2^u-1) (fun _=>2^(t-u)-1) := by
  intro _
  change 2^u-1+2^u*(2^(t-u)-1)<2^t
  have left : 2^u-1+1=2^u := Nat.sub_add_cancel (Nat.two_pow_pos u)
  have right : 2^(t-u)-1+1=2^(t-u) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have size : 2^u*2^(t-u)=2^t := by rw [←pow_add,Nat.add_sub_of_le depth]
  nlinarith

theorem last_cell_indicator (t u : ℕ) (positive : 1≤t) (depth : u≤t)
    (z : UnaryBox (2^(t-u)-1+1)) :
    wrap t (columnOne t positive)
      (cellPoint u (fun _=>2^u-1) (fun _=>2^(t-u)-1) (last_cell t u depth) z)=
      ∏i : Unit,binomial (z i) (Fin.last (2^(t-u)-1)) := by
  rw [Fintype.prod_unique]
  change (if q t≤(2^u-1+2^u*(z ()).val)+1 then (1:ℤ) else 0)=
    ((z ()).val.choose (2^(t-u)-1):ℤ)
  have left : 2^u-1+1=2^u := Nat.sub_add_cancel (Nat.two_pow_pos u)
  have right : 2^(t-u)-1+1=2^(t-u) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have size : 2^u*2^(t-u)=q t := by rw [←pow_add,Nat.add_sub_of_le depth];rfl
  have pos := Nat.two_pow_pos u
  have small : (z ()).val≤2^(t-u)-1 := Nat.le_of_lt_succ (z ()).isLt
  by_cases endpoint : (z ()).val=2^(t-u)-1
  · rw [if_pos (by nlinarith),endpoint,Nat.choose_self,Nat.cast_one]
  · have strict : (z ()).val<2^(t-u)-1 := by omega
    have weighted := Nat.mul_lt_mul_of_pos_left strict pos
    rw [if_neg (by nlinarith),Nat.choose_eq_zero_of_lt strict,Nat.cast_zero]

theorem local_lower (t b u : ℕ) (positive : 1≤t) (depth : u≤t)
    (h : Local u (creation t b+1)
      (fun x=>(table t b (columnOne t positive) x : Word (creation t b+1)))) :
    factOrder (2^(t-u)-1)≤creation t b := by
  have word := h (fun _=>2^u-1) (fun _=>2^(t-u)-1) (last_cell t u depth)
  have zero := (ordinary_iff_price_zero _ _).mp word
  rw [chart_price] at zero
  have eq : (fun z : UnaryBox (2^(t-u)-1+1)=>(2:ℤ)^creation t b*wrap t (columnOne t positive)
      (cellPoint u (fun _=>2^u-1) (fun _=>2^(t-u)-1) (last_cell t u depth) z))=
      (fun z : UnaryBox (2^(t-u)-1+1)=>(2:ℤ)^creation t b*∏i : Unit,binomial (z i) (Fin.last (2^(t-u)-1))) := by
    funext z;rw [last_cell_indicator t u positive depth z]
  rw [eq,scaled_binomial_price] at zero
  simp only [factorialWeight,Fintype.prod_unique,Fin.val_last] at zero
  change factOrder (2^(t-u)-1)-creation t b=0 at zero
  omega

theorem local_exact (t b u : ℕ) (positive : 1≤t) (depth : u≤t) :
    (∀j : Fin (q t),Local u (creation t b+1) (fun x=>(table t b j x : Word (creation t b+1)))) ↔
      factOrder (2^(t-u)-1)≤creation t b :=
  ⟨fun h=>local_lower t b u positive depth (h (columnOne t positive)),
    fun h j=>local_upper t b u depth h j⟩

#print axioms chart_price
#print axioms local_upper
#print axioms local_lower
#print axioms local_exact

end
end Paper7.CreationPrice
