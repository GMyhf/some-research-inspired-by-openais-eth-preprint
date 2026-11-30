import Paper7.FinitePrecisionChooseChain
import Paper7.FinitePrecisionProductEvaluation
import Paper7.FinitePrecisionSchedule

/-! A finite-word implementation of the stated binomial chain: one
charged falling-product circuit and one legal public shift at each stage,
with a single initial word of exactly the summed required precision. -/

namespace Paper7.FinitePrecision

open TreeDescent HomogeneousCompilation ProductContraction
open scoped BigOperators

def binLoss (s : ℕ) := 2^s-1

def oddFactor (s : ℕ) := ordCompl[2] (2^s).factorial

theorem oddFactor_spec (s : ℕ) : Odd (oddFactor s) ∧ (2^s).factorial=2^(binLoss s)*oddFactor s := by
  refine ⟨Nat.not_even_iff_odd.mp (fun h=>Nat.not_dvd_ordCompl Nat.prime_two (Nat.factorial_ne_zero _) h.two_dvd),?_⟩
  have h := Nat.ordProj_mul_ordCompl_eq_self (2^s).factorial 2
  change 2^((2^s).factorial.factorization 2)*oddFactor s=(2^s).factorial at h
  simpa only [factorial_valuation_two_power,binLoss] using h.symm

def fallExpr : ℕ→Expr ℤ Unit
  | 0 => .atom (.inr 1)
  | k+1 => .binary .mul (fallExpr k) (.binary .add (.atom (.inl ())) (.atom (.inr (-(k:ℤ)))))

def binNumerator (s w : ℕ) : Expr ℤ Unit :=
  .binary .mul (fallExpr (2^s)) (.atom (.inr (geometric (1-(oddFactor s:ℤ)) (binLoss s+w))))

theorem fallExpr_cost (k : ℕ) : (fallExpr k).ops=2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fallExpr,Expr.ops,ih];omega

theorem binNumerator_cost (s w : ℕ) : ((binNumerator s w).compile).gates=2*2^s+1 := by
  simp [binNumerator,Expr.compile_ops,Expr.ops,fallExpr_cost]

theorem fallExpr_values {S : Type} [CommRing S] (φ : ℤ→+*S) (y : ℕ) (k : ℕ) :
    (fallExpr k).evalMap φ (fun _=>(y:S))=φ (y.descFactorial k) := by
  induction k with
  | zero => simp [fallExpr,Expr.evalMap,Wire.evalMap]
  | succ k ih =>
    simp only [fallExpr,Expr.evalMap,Wire.evalMap,TreeDescent.Op.eval,Sum.elim_inl,Sum.elim_inr,ih]
    by_cases hk : k≤y
    · rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk,map_mul,map_sub,map_neg]
      simp [sub_eq_add_neg,mul_comm]
    · have hy : y<k := by omega
      simp [Nat.descFactorial_of_lt hy]

theorem binNumerator_values (s w y : ℕ) :
    (binNumerator s w).compile.evalMap (Int.castRingHom (Word (binLoss s+w))) (fun _=>y) ()=
      (((2^(binLoss s)*y.choose (2^s) : ℕ)) : Word (binLoss s+w)) := by
  let φ := Int.castRingHom (Word (binLoss s+w))
  let o : ℤ := oddFactor s
  let g := geometric (1-o) (binLoss s+w)
  have ho : Odd o := by
    obtain ⟨k,hk⟩ := (oddFactor_spec s).1
    refine ⟨(k:ℤ),?_⟩
    change (oddFactor s : ℤ)=2*(k:ℤ)+1
    exact_mod_cast hk
  have hi : φ (o*g)=1 := by
    change ((o*g:ℤ) : Word (binLoss s+w))=1
    rw [←Int.cast_one (R:=Word (binLoss s+w)),ZMod.intCast_eq_intCast_iff]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using inverse_at_precision o ho (binLoss s+w)
  rw [expr_compile]
  change (fallExpr (2^s)).evalMap φ (fun _=>y)*φ g=_
  rw [fallExpr_values,Nat.descFactorial_eq_factorial_mul_choose,(oddFactor_spec s).2]
  calc
    _=φ (o*g)*((2^(binLoss s)*y.choose (2^s) : ℕ):Word (binLoss s+w)) := by simp [φ,o];ring
    _=_ := by rw [hi,one_mul]

private theorem shift_multiple (w a y : ℕ) :
    2^a∣(((2^a*y:ℕ):Word (a+w))).val ∧
      publicShift w a (((2^a*y:ℕ):Word (a+w)))=(y:Word w) := by
  have h := normalize_multiple a a w le_rfl (y:ℤ)
  simpa [normalizeWord,narrow] using h

def required (w : ℕ) : List ℕ→ℕ
  | [] => w
  | s::ss => binLoss s+required w ss

theorem required_eq (w : ℕ) (ss : List ℕ) : required w ss=(ss.map binLoss).sum+w := by
  induction ss with
  | nil => simp [required]
  | cons s ss ih => simp [required,ih,add_assoc]

noncomputable def runChain (w : ℕ) : (ss : List ℕ)→Word (required w ss)→Option (Word w)
  | [],y => some y
  | s::ss,y =>
    let h := required w ss
    let z := (binNumerator s h).compile.evalMap (Int.castRingHom (Word (binLoss s+h))) (fun _=>y) ()
    if 2^(binLoss s)∣z.val then runChain w ss (publicShift h (binLoss s) z) else none

theorem runChain_correct (w : ℕ) (ss : List ℕ) (y : ℕ) :
    runChain w ss (y : Word (required w ss))=some (chooseChain ss y : Word w) := by
  induction ss generalizing y with
  | nil => rfl
  | cons s ss ih =>
    rw [runChain]
    rw [binNumerator_values]
    have h := shift_multiple (required w ss) (binLoss s) (y.choose (2^s))
    rw [if_pos h.1,h.2,ih];rfl

def chainGates (w : ℕ) : List ℕ→ℕ
  | [] => 0
  | s::ss => (binNumerator s (required w ss)).compile.gates+chainGates w ss

theorem chainGates_eq (w : ℕ) (ss : List ℕ) : chainGates w ss=(ss.map (fun s=>2*2^s+1)).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [chainGates,binNumerator_cost,List.map_cons,List.sum_cons,ih]

#print axioms oddFactor_spec
#print axioms binNumerator_values
#print axioms runChain_correct
#print axioms required_eq
#print axioms chainGates_eq

end Paper7.FinitePrecision
