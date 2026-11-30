import Paper7.SampleCurveSemantics
import Paper7.SampleCurveLagrange

/-! Finite word precision preserves the unique lowest valuation at the endpoint
of the extremal sample. This is a lower bound for every legal original quotient. -/

namespace Paper7.SampleCurve

open Finset Polynomial
open TruncatedProbeMenu (Base reduce)
open FinitePrecision PromisePrecision
open scoped BigOperators

private theorem delta_bound {S : Finset ℕ} {m p a D : ℕ} (hm : m∈S) (hp : 0<p)
    (hf : ∀x∈S,x≤m) (hD : ∀x∈S,(denominator S x).natAbs.factorization 2 ≤ D)
    (he : (denominator S m).natAbs.factorization 2 = D)
    (ht : Terminal (raw S) [] p a (values S p m)) : D≤a := by
  classical
  obtain ⟨P,v,hP,hv⟩ := (terminal_numerator ..).mp ht
  obtain ⟨w,hw,hunit⟩ := weights hD
  obtain ⟨z,ez⟩ := integral_difference ⟨m,hm⟩ D w hw P
  let t (x:ℕ) : Base := if h : x∈S then v ⟨x,h⟩ else 0
  have tx (x:ℕ) (hx:x∈S) : t x=v ⟨x,hx⟩ := dif_pos hx
  let V := ∑x ∈ S,w x*t x
  have scale_eq : (2:Base)^a*V=(2:Base)^D*z := by
    rw [←ez,Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [tx _ hx,show P.eval (x:Base)=_ from hP ⟨x,hx⟩]
    ring
  have small (x:ℕ) (hx:x∈S) : reduce 1 (t x) = (x.choose m : Word 1) := by
    rw [tx _ hx,← reduce_narrow (show 1≤p by omega),hv]
    exact map_natCast _ _
  have delta : reduce 1 V = reduce 1 (w m) := by
    dsimp only [V]
    rw [map_sum,sum_eq_single_of_mem m hm]
    · rw [map_mul,small m hm,Nat.choose_self,Nat.cast_one,mul_one]
    · intro x hx heq
      rw [map_mul,small x hx,Nat.choose_eq_zero_of_lt (lt_of_le_of_ne (hf x hx) heq),Nat.cast_zero,mul_zero]
  by_contra! ha
  have ve : V=2^(D-a)*z := by
    apply mul_left_cancel₀ (two_pow_ne_zero a)
    rw [scale_eq,←mul_assoc,←pow_add,Nat.add_sub_of_le ha.le]
  have dv : (2:Base)^1 ∣ V := by
    rw [ve]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 1≤D-a)) _
  haveI : Nontrivial (Word 1) := (inferInstance : Nontrivial (ZMod 2))
  exact ((hunit m hm he).map (reduce 1)).ne_zero (delta.symm.trans ((reduce_zero_iff 1 V).mpr dv))

/-- Concrete attaining sample, including the singleton and every sample size up to m+1. -/
theorem sharp_small {m k p : ℕ} (hk : k≤m) (hp : 0<p) :
    ∃ S ⊆ range (m+1), S.card=k+1 ∧ ∀a,Terminal (raw S) [] p a (values S p m) → price m m k≤a := by
  classical
  obtain ⟨T,hT,hkT,count⟩ := extremal_nodes hk
  let S := insert m T
  have hmt : m ∉ T := fun h => (Nat.lt_irrefl _) (mem_range.mp (hT h))
  have hc : S.card=k+1 := by rw [show S=insert m T from rfl,card_insert_of_notMem hmt,hkT]
  have hb : ∀x∈S,x≤m := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · exact (mem_range.mp (hT hx)).le
  refine ⟨S,fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hb x hx)),hc,fun a h => ?_⟩
  apply delta_bound (mem_insert_self m T) hp hb _ (denominator_at_endpoint hT count) h
  intro x hx
  have e := denominator_le (S:=S) hx hb
  rwa [hc,Nat.add_sub_cancel] at e

/-- For every allowed cardinality, adding extra measurements beyond m+1 retains
the lower bound while every sample satisfies the matching exact interpolation upper bound. -/
theorem sharp {W m n p : ℕ} (hm : m≤W) (hn : 0<n) (hnW : n≤W+1) (hp : 0<p) :
    (∀S : Finset ℕ, S⊆range (W+1) → S.card=n →
      Terminal (raw S) [] p (price m m (n-1)) (values S p m)) ∧
    ∃S ⊆ range (W+1), S.card=n ∧
      IsLeast {a | Terminal (raw S) [] p a (values S p m)} (price m m (n-1)) := by
  classical
  refine ⟨fun S _ hc => hc ▸ upper S p m, ?_⟩
  let k := min (n-1) m
  obtain ⟨T,hT,hc,Tbound⟩ := sharp_small (m:=m) (p:=p) (k:=k) (min_le_right ..) hp
  have hTU : T ⊆ range (W+1) := hT.trans (range_mono (by omega))
  obtain ⟨S,hTS,hSU,hS⟩ := exists_subsuperset_card_eq hTU (n:=n)
    (by rw [hc];dsimp only [k];omega) (by simpa using hnW)
  refine ⟨S,hSU,hS,?_,fun a ha => ?_⟩
  · rw [←hS];exact upper S p m
  · have hrestrict := restrict (f:=fun x => (x.choose m : Word p)) hTS ha
    have hlow := Tbound a hrestrict
    by_cases small : n-1 ≤ m
    · simpa only [k,min_eq_left small] using hlow
    · rw [full (le_refl m) (by omega : m/2≤n-1)]
      rw [show k=m from min_eq_right (by omega),full (le_refl m) (by omega : m/2≤m)] at hlow
      exact hlow

#print axioms sharp_small
#print axioms sharp

end Paper7.SampleCurve
