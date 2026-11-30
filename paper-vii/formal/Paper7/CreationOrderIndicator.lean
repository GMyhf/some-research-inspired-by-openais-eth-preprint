import Paper7.CreationOrderVisibility

/-! The actual pair of canonical sections isolates a residue fiber with
coefficient 2^c, including the wrap from zero to 2^c−1. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
variable {S:Type*}

theorem canonical_mem {A:Order S} {c:ℕ} {f:S→Word c} (h:Represents A c f) :
    digit f ∈ K A c := Algebra.subset_adjoin (Or.inr ⟨f,True.intro,h,rfl⟩)

private theorem neg_one_val (n:ℕ) (h:0<n) : (-1:ZMod n).val=n-1 := by
  cases n with
  | zero=>omega
  | succ n=>exact ZMod.val_neg_one n

theorem wrap {c:ℕ} (hc:0<c) (r:Word c) :
    (1:Base)+((r-1).val:Base)-(r.val:Base)=if r=0 then (2:Base)^c else 0 := by
  haveI : Fact (1<2^c) := ⟨one_lt_pow₀ (by decide) hc.ne'⟩
  have hn := Nat.two_pow_pos c
  by_cases h:r=0
  · subst r
    simp only [zero_sub,ZMod.val_zero,Nat.cast_zero,sub_zero,if_true,neg_one_val _ hn,Nat.cast_sub hn,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [if_neg h,ZMod.val_sub (by rw [ZMod.val_one];exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr h)),ZMod.val_one,
      Nat.cast_sub (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr h)),Nat.cast_one]
    ring

theorem fiber_indicator {A:Order S} {c:ℕ} (hc:0<c) {v:S→Base} (hv:v∈A) (t:Word c) :
    (fun s=>if reduce c (v s)=t then (2:Base)^c else 0) ∈ K A c := by
  classical
  let r (s:S) := reduce c (v s)-t
  have hr : Represents A c r := by
    refine ⟨v-(algebraMap Base (S→Base) (t.val:Base)),A.sub_mem hv (A.algebraMap_mem _),fun s=>?_⟩
    change reduce c (v s-(t.val:Base))=_
    simp [r]
  have hr' : Represents A c (fun s=>r s-1) := by
    obtain ⟨u,hu,e⟩:=hr
    exact ⟨u-1,A.sub_mem hu A.one_mem,fun s=>by simp only [Pi.sub_apply,Pi.one_apply,map_sub,map_one,e]⟩
  have h := (K A c).sub_mem ((K A c).add_mem (K A c).one_mem (canonical_mem hr')) (canonical_mem hr)
  convert h using 1
  funext s
  have ew := wrap hc (r s)
  simpa only [r,sub_eq_zero] using ew.symm

#print axioms fiber_indicator

end Paper7.CreationOrder
