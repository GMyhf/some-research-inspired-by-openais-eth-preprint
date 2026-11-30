import Paper7.FinitePrecisionPromiseTerminal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! Explicit products of separating coordinates generate dyadic
multiples of every point idempotent on an arbitrary finite point table. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open TruncatedProbeMenu (Base reduce oddDenominators)
open scoped BigOperators

theorem remove_odd_factor (z : ℤ) (hz:z≠0) :
    ∃u:Base,(z:Base)*u=(2:Base)^(z.natAbs.factorization 2) := by
  let n:=z.natAbs
  have hn : n≠0 := Int.natAbs_ne_zero.mpr hz
  let q : ℕ:=ordCompl[2] n
  let d : oddDenominators := ⟨(q:ℤ),by
    change (q:ℤ).natAbs.Coprime 2
    simpa only [Int.natAbs_natCast] using (Nat.coprime_ordCompl Nat.prime_two hn).symm⟩
  let u:=IsLocalization.mk' Base 1 d
  have hu : (q:Base)*u=1 := by
    have h:=IsLocalization.mk'_spec' (S:=Base) 1 d
    simpa only [map_one,eq_intCast,Int.cast_natCast,d,u] using h
  have hv : (n:Base)=(2:Base)^(n.factorization 2)*(q:Base) := by
    have h:=congrArg (fun j:ℕ=>(j:Base)) (Nat.ordProj_mul_ordCompl_eq_self n 2)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h.symm
  have he : (n:Base)*u=(2:Base)^(n.factorization 2) := by
    calc
      (n:Base)*u = ((2:Base)^(n.factorization 2)*(q:Base))*u := congrArg (·*u) hv
      _ = _ := by rw [mul_assoc,hu,mul_one]
  rcases Int.natAbs_eq z with h|h
  · have hc : (z:Base)=(n:Base) := by simpa only [n,Int.cast_natCast] using congrArg (fun j:ℤ=>(j:Base)) h
    exact ⟨u,hc ▸ he⟩
  · have hc : (z:Base)=-(n:Base) := by simpa only [n,Int.cast_natCast,Int.cast_neg] using congrArg (fun j:ℤ=>(j:Base)) h
    exact ⟨-u,by rw [hc,neg_mul_neg];exact he⟩

variable {I S : Type*}
variable (raw : I→S→ℤ)

/-- An exact separating coordinate exists for each ordered pair of distinct
points. The minimum required valuation itself selects the coordinate. -/
def DistinctRows := ∀x y:S,x≠y→∃i,raw i x≠raw i y

private theorem order_exists (hd:DistinctRows raw) (x y:S) (hxy:x≠y) :
    ∃b:ℕ,∃i:I,raw i x≠raw i y ∧ (raw i x-raw i y).natAbs.factorization 2=b := by
  obtain ⟨i,hi⟩:=hd x y hxy
  exact ⟨_,i,hi,rfl⟩

noncomputable def gapOrder (hd:DistinctRows raw) (x y:S) (hxy:x≠y) :=
  by classical exact Nat.find (order_exists raw hd x y hxy)

theorem gapOrder_min (hd:DistinctRows raw) (x y:S) (hxy:x≠y) (i:I) (hi:raw i x≠raw i y) :
    gapOrder raw hd x y hxy≤(raw i x-raw i y).natAbs.factorization 2 :=
  by classical exact Nat.find_min' (order_exists raw hd x y hxy) ⟨i,hi,rfl⟩

private theorem pair_separator (hd:DistinctRows raw) (x y:S) (hxy:x≠y) :
    ∃v∈evaluationOrder raw,v x=(2:Base)^gapOrder raw hd x y hxy ∧ v y=0 := by
  classical
  obtain ⟨i,hi,he⟩:=Nat.find_spec (order_exists raw hd x y hxy)
  obtain ⟨u,hu⟩:=remove_odd_factor (raw i x-raw i y) (sub_ne_zero.mpr hi)
  let a:=evaluationOrder raw
  let v : S→Base:=fun z=>((raw i z:Base)-(raw i y:Base))*u
  have hraw : (fun z=>(raw i z:Base))∈a := Algebra.subset_adjoin (Set.mem_range_self i)
  have hv : v∈a := a.mul_mem (a.sub_mem hraw (a.algebraMap_mem (raw i y:Base))) (a.algebraMap_mem u)
  refine ⟨v,hv,?_,?_⟩
  · change ((raw i x:Base)-(raw i y:Base))*u=_
    rw [←Int.cast_sub,hu];exact congrArg ((2:Base)^·) he
  · simp [v]

variable [Fintype S] [DecidableEq S]

noncomputable def pointDepth (hd:DistinctRows raw) (x:S) :=
  ∑y : {y:S // y≠x}, gapOrder raw hd x y.val (Ne.symm y.property)

noncomputable def conductorBound (hd:DistinctRows raw) := Finset.univ.sup (pointDepth raw hd)

theorem point_idempotent (hd:DistinctRows raw) (x:S) :
    (fun z:S=>if x=z then (2:Base)^pointDepth raw hd x else 0)∈evaluationOrder raw := by
  classical
  have hsep (y:{y:S // y≠x}) := pair_separator raw hd x y.val (Ne.symm y.property)
  choose v hv ex ey using hsep
  let a:=evaluationOrder raw
  have hp : (∏y,v y)∈a := a.prod_mem (fun y _=>hv y)
  convert hp using 1
  funext z
  rw [Finset.prod_apply]
  by_cases h:x=z
  · subst z;rw [if_pos rfl]
    simp only [ex,pointDepth,Finset.prod_pow_eq_pow_sum]
  · rw [if_neg h];symm
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨z,Ne.symm h⟩:{y:S // y≠x})) (ey _)

theorem conductor_mem (hd:DistinctRows raw) (f:S→Base) :
    scale (conductorBound raw hd) f∈evaluationOrder raw := by
  classical
  let C:=conductorBound raw hd
  let c:=pointDepth raw hd
  let v (x z:S) := if x=z then (2:Base)^(c x) else 0
  let d (x:S) := (2:Base)^(C-c x)*f x
  let a:=evaluationOrder raw
  have hm (x:S) : (fun z=>d x*v x z)∈a :=
    a.mul_mem (a.algebraMap_mem (d x)) (point_idempotent raw hd x)
  have he : (∑x:S, fun z=>d x*v x z)=scale C f := by
    funext z
    simp only [Finset.sum_apply,v,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,scale,d]
    have hz : c z≤C := Finset.le_sup (f:=c) (Finset.mem_univ z)
    rw [mul_right_comm,←pow_add,Nat.sub_add_cancel hz]
  rw [←he];exact a.sum_mem (fun x _=>hm x)

theorem all_sampled_tables (hd:DistinctRows raw) (w:ℕ) (f:S→Word w) :
    Terminal raw [] w (conductorBound raw hd) f :=
  terminal_from_conductor f (conductor_mem raw hd)

#print axioms remove_odd_factor
#print axioms point_idempotent
#print axioms conductor_mem
#print axioms all_sampled_tables

end Paper7.PromisePrecision
