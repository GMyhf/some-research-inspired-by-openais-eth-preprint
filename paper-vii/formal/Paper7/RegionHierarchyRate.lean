import Paper7.RegionHierarchyDemand
import Paper7.CircuitBlocksRate
import Mathlib.Algebra.Order.Floor.Semiring

namespace Paper7.RegionHierarchy
open ReductionCalls

noncomputable def sourceToll (U:ℕ) (c:ℝ) (M δ:Fin n→ℕ) (v:Fin n):ℝ:=c*(CircuitBlocks.fee (M v) (δ v)+Real.logb 2 U)
noncomputable def ceilingToll (U:ℕ) (c:ℝ) (M δ:Fin n→ℕ) (v:Fin n):ℕ:=⌈sourceToll U c M δ v⌉₊

theorem log_large (U:ℕ) (large:2≤U):1≤Real.logb 2 U:=by
  calc 1=Real.logb 2 2:=(Real.logb_self_eq_one (by norm_num:(1:ℝ)<2)).symm
       _≤Real.logb 2 U:=Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast large)

theorem toll_sum (U:ℕ) (c:ℝ) (M δ:Fin n→ℕ) (large:2≤U) (pos:0≤c) (xs:List (Fin n)):
    (((xs.map (fun i=>ceilingToll U c M δ i+2)).sum:ℕ):ℝ)≤
      c*(xs.map (fun i=>CircuitBlocks.fee (M i) (δ i))).sum+(c+3)*xs.length*Real.logb 2 U:=by
  induction xs with
  | nil=>simp
  | cons v xs ih=>
    have lg:=log_large U large
    have nn:0≤sourceToll U c M δ v:=mul_nonneg pos (add_nonneg (CircuitBlocks.fee_nonneg ..) (by linarith))
    have bound:((ceilingToll U c M δ v:ℕ):ℝ)≤c*(CircuitBlocks.fee (M v) (δ v)+Real.logb 2 U)+1:=(Nat.ceil_lt_add_one nn).le
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_succ]
    linarith only [ih,bound,lg]

theorem rounded (U:ℕ) (c:ℝ) (M δ:Fin n→ℕ) (v:Fin n):
    (2:ℝ)^sourceToll U c M δ v≤((2^ceilingToll U c M δ v:ℕ):ℝ):=by
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

/-- The original degree-sensitive exponent, including zero-edge vertices and
every rooted prefix. Both public constants are uniform across the diagram. -/
theorem Code.original_rate {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (U:ℕ) (c:ℝ) (M δ height:Fin n→ℕ)
    (large:2≤U) (nonneg:0≤c)
    (base:∀v x,(P.own v x:ℝ)≤(2:ℝ)^sourceToll U c M δ v*(1+(2:ℝ)^height v))
    (calls:∀v x,((queries P.answer (P.body v x)).length:ℝ)≤(2:ℝ)^sourceToll U c M δ v)
    (v:Fin n) (x:Interface a v):
    ∃e xs,Prefix D v e xs ∧ xs.length≤n ∧
      (P.fee v x:ℝ)≤(2:ℝ)^((height e:ℝ)+c*(xs.map (fun i=>CircuitBlocks.fee (M i) (δ i))).sum+
        (c+3)*xs.length*Real.logb 2 U):=by
  let s:=ceilingToll U c M δ
  have one (i:Fin n) (y:Interface a i):P.own i y≤2^s i*(1+2^height i):=by
    have h:=(base i y).trans (mul_le_mul_of_nonneg_right (rounded U c M δ i) (show 0≤1+(2:ℝ)^height i by positivity))
    exact_mod_cast h
  have count (i:Fin n) (y:Interface a i):(queries P.answer (P.body i y)).length≤2^s i:=by exact_mod_cast (calls i y).trans (rounded U c M δ i)
  obtain ⟨e,xs,path,time_⟩:=P.path_time height s one count v x
  have cast:(P.fee v x:ℝ)≤(2:ℝ)^exponent (fun i=>s i+2) height e xs:=by exact_mod_cast time_
  rw [←Real.rpow_natCast] at cast
  refine ⟨e,xs,path,path.depth.trans v.isLt,cast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  rw [exponent,Nat.cast_add];have budget:=toll_sum U c M δ large nonneg xs
  dsimp [s];linarith only [budget]

end Paper7.RegionHierarchy
#print axioms Paper7.RegionHierarchy.Code.original_rate

