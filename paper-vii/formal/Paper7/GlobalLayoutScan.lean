import Paper7.GlobalLayoutPhysical
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-! Scanning a listed set of named signs realizes the exact upper bound.
Balanced blocks and the original ceiling of the squared real logarithm
give the stated asymptotic scale, including odd vertex counts. -/
noncomputable section
namespace Paper7.GlobalLayout.Query
open Finset Cube
open scoped Classical
variable {A:Type} [DecidableEq A]

def scan (f:(A→Bool)→Bool):List A→Tree A
  | []=>.done (f (fun _=>false))
  | a::v=>.ask a (scan (fun x=>f (Function.update x a false)) v) (scan (fun x=>f (Function.update x a true)) v)

theorem scanned (v:List A) (x:A→Bool) (f:(A→Bool)→Bool):
    output x (scan f v)=f (fun a=>if a∈v then x a else false) ∧ reads x (scan f v)=v.toFinset:=by
  induction v generalizing f with
  | nil=>simp [scan,reads,output]
  | cons a v ih=>
    have updated (j:A):Function.update (fun i=>if i∈v then x i else false) a (x a) j=(if j∈a::v then x j else false):=by
      by_cases eq:j=a
      · subst j;simp
      · simp [eq]
    cases h:x a
    · have s:=ih (fun y=>f (Function.update y a false))
      simp only [scan,output,reads,h,Bool.false_eq_true,if_false,List.toFinset_cons]
      refine ⟨s.1.trans (congrArg f (funext (fun j=>by simpa only [h] using updated j))),congrArg (insert a) s.2⟩
    · have s:=ih (fun y=>f (Function.update y a true))
      simp only [scan,output,reads,h,if_true,List.toFinset_cons]
      refine ⟨s.1.trans (congrArg f (funext (fun j=>by simpa only [h] using updated j))),congrArg (insert a) s.2⟩

theorem all_signs (a b K:ℕ):∃c:Tree (Address (Host.M a b) K),∀x,
    (output x c=true↔Host.accepts_ x) ∧ (reads x c).card=Host.M a b*K:=by
  let v:List (Address (Host.M a b) K):=Finset.univ.toList
  let f:=fun x:Input (Host.M a b) K=>decide (wins x)
  refine ⟨scan f v,?_⟩;intro x
  obtain ⟨out,seen⟩:=scanned v x f
  refine ⟨?_,?_⟩
  · rw [out];simp [f,v,Host.physical]
  · rw [seen];simp [v]

def scale (n:ℕ):ℝ:=(Real.logb 2 ((n:ℝ)+2))^2
def copies (n:ℕ):ℕ:=⌈scale n⌉₊
theorem original_scale (a b:ℕ) (balance:b=a ∨ b=a+1):
    let n:=Host.N a b;let m:=Host.M a b
    0<copies n ∧ (n:ℝ)^2*scale n/8≤(m*copies n:ℕ) ∧ ((m*copies n:ℕ):ℝ)≤(n:ℝ)^2*scale n:=by
  let n:=Host.N a b;let m:=Host.M a b
  have one:1≤Real.logb 2 ((n:ℝ)+2):=by
    have h:=Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) (by norm_num:0<(2:ℝ)) (show 2≤(n:ℝ)+2 by have:=Nat.cast_nonneg (α:=ℝ) n;linarith)
    simpa using h
  have hs:1≤scale n:=by unfold scale;nlinarith
  have below:scale n≤(copies n:ℝ):=Nat.le_ceil _
  have above:(copies n:ℝ)≤2*scale n:=by have:=Nat.ceil_lt_add_one (show 0≤scale n by linarith);change (⌈scale n⌉₊:ℝ)≤_;linarith
  have lower:n^2≤8*m:=by rcases balance with rfl|rfl <;>dsimp [n,m,Host.M,Host.N] <;>nlinarith
  have upper:2*m≤n^2:=by rcases balance with rfl|rfl <;>dsimp [n,m,Host.M,Host.N] <;>nlinarith
  have L:(n:ℝ)^2≤8*(m:ℝ):=by exact_mod_cast lower
  have U:2*(m:ℝ)≤(n:ℝ)^2:=by exact_mod_cast upper
  change 0<copies n ∧ (n:ℝ)^2*scale n/8≤((m*copies n:ℕ):ℝ) ∧ ((m*copies n:ℕ):ℝ)≤(n:ℝ)^2*scale n
  rw [Nat.cast_mul]
  refine ⟨Nat.ceil_pos.mpr (by linarith),?_,?_⟩
  · have l:=mul_le_mul_of_nonneg_right L (by linarith:0≤scale n)
    have r:=mul_le_mul_of_nonneg_left below (Nat.cast_nonneg m:0≤(m:ℝ));nlinarith
  · have l:=mul_le_mul_of_nonneg_right U (by linarith:0≤scale n)
    have r:=mul_le_mul_of_nonneg_left above (Nat.cast_nonneg m:0≤(m:ℝ));nlinarith
end Paper7.GlobalLayout.Query
#print axioms Paper7.GlobalLayout.Query.all_signs
#print axioms Paper7.GlobalLayout.Query.original_scale
