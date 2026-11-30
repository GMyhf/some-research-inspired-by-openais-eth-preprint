import Paper7.NormalBarrierFieldKernel
import Mathlib.Logic.Equiv.Fin.Basic

/-! Independent nonempty Boolean tables in finite blocks define actual
global hard inputs. The scalar extension-field response factors into
one binary-linear form per block, so the bound applies even to arbitrary
weights inside each block and on the remaining coordinates. -/

namespace Paper7.NormalBarrier.FieldProbe
open scoped BigOperators

variable {I J K Ω:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
  [Field K] [DecidableEq K] [CharP K 2] [Fintype Ω]

abbrev BlockWord (I J:Type*) (m:ℕ) := (Fin m→I)×J
abbrev BlockQuery (I J K:Type*) (m:ℕ) := (Fin m→I→K)×(J→K)
abbrev Family (I:Type*) [Fintype I] [DecidableEq I] (m:ℕ) := Fin m→inputs I

def globalRead {m:ℕ} (q:BlockQuery I J K m) (A:BlockWord I J m→ZMod 2) : K :=
  ∑x,embed (A x)*(∏i,q.1 i (x.1 i))*q.2 x.2

def familyTable {m:ℕ} (a:Family I m) (tail:J) (x:BlockWord I J m) : ZMod 2 :=
  (∏i,(a i).val (x.1 i))*(if x.2=tail then 1 else 0)

omit [Fintype J] in
theorem family_nonzero {m:ℕ} (a:Family I m) (tail:J) : ∃x,familyTable a tail x≠0 := by
  classical
  have wit (i:Fin m) : ∃x,(a i).val x≠0 := by
    by_contra! no
    exact (Finset.ne_of_mem_erase (a i).property) (funext no)
  choose x yes using wit
  refine ⟨(x,tail),?_⟩
  simpa [familyTable] using Finset.prod_ne_zero_iff.mpr (fun i (_:i∈(Finset.univ:Finset (Fin m))) => yes i)

omit [Fintype K] [DecidableEq K] in
theorem factored {m:ℕ} (q:BlockQuery I J K m) (a:Family I m) (tail:J) :
    globalRead q (familyTable a tail)= (∏i,linearRead (q.1 i) (a i).val)*q.2 tail := by
  classical
  unfold globalRead familyTable
  rw [Fintype.sum_prod_type]
  have sumTail (x:Fin m→I) : (∑j:J,embed ((∏i,(a i).val (x i))*(if j=tail then 1 else 0))*
    (∏i,q.1 i (x i))*q.2 j)=(∏i,embed ((a i).val (x i))*q.1 i (x i))*q.2 tail := by
    rw [Finset.sum_eq_single tail]
    · simp [Finset.prod_mul_distrib]
    · intro j _ h; simp [h]
    · simp
  simp only [sumTail,←Finset.sum_mul]
  rw [←Fintype.prod_sum (fun (i:Fin m) (x:I) => embed ((a i).val x)*q.1 i x)]
  rfl

omit [Fintype K] in
theorem total_hits {m:ℕ} (q:BlockQuery I J K m) (tail:J) :
    (∑a:Family I m,Adaptive.detect globalRead (0:BlockWord I J m→ZMod 2) (familyTable a tail) q)
      ≤∏i:Fin m,(∑b:inputs I,(marked (q.1 i) b:ℝ)) := by
  classical
  have z : globalRead q (0:BlockWord I J m→ZMod 2)=0 := by simp [globalRead]
  have point (a:Family I m) : Adaptive.detect globalRead (0:BlockWord I J m→ZMod 2) (familyTable a tail) q≤
      ∏i:Fin m,(marked (q.1 i) (a i):ℝ) := by
    by_cases hit:globalRead q (familyTable a tail)=0
    · rw [Adaptive.detect,hit,z,if_neg (not_not.mpr rfl)]
      positivity
    · have non : ∀i,linearRead (q.1 i) (a i).val≠0 :=
        fun i => Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (by rwa [←factored] : (∏j,linearRead (q.1 j) (a j).val)*q.2 tail≠0)).1 i (Finset.mem_univ i)
      simp [Adaptive.detect,z,hit,marked,non]
  rw [Fintype.prod_sum (fun (i:Fin m) (b:inputs I) => (marked (q.1 i) b:ℝ))]
  exact Finset.sum_le_sum (fun a _ => point a)

theorem family_size (m:ℕ) : Fintype.card (Family I m)=(2^Fintype.card I-1)^m := by
  simp [Family,Fintype.card_coe,input_card]

noncomputable def survival (e:ℕ) : ℝ := 1-((2:ℝ)^(e+1))⁻¹

theorem survival_pos (e:ℕ) : 0<survival e := by
  apply sub_pos.mpr
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))

theorem adaptive_blocks [Nonempty I] {m:ℕ} (tail:J) (e:ℕ) (fieldSize:Fintype.card K=2^e) (room:e<Fintype.card I)
    (μ:Ω→ℝ) (positive:∀ω,0≤μ ω) (P:Ω→Adaptive.Algorithm (BlockQuery I J K m) K) (ε:ℝ)
    (zero:Adaptive.probability μ globalRead (0:BlockWord I J m→ZMod 2) P≤ε)
    (yes:∀A:BlockWord I J m→ZMod 2,(∃x,A x≠0)→1-ε≤Adaptive.probability μ globalRead A P) :
    (1-2*ε)/(survival e)^m ≤ Adaptive.expected μ globalRead (0:BlockWord I J m→ZMod 2) P := by
  let B := (Fintype.card (inputs I):ℝ)
  have bp : 0<B := by
    dsimp [B]; exact_mod_cast (show 0<Fintype.card (inputs I) by rw [Fintype.card_coe,input_card]; have h := Fintype.card_pos (α := I); have two := Nat.one_lt_pow (by omega : Fintype.card I≠0) (by decide : 1<2); omega)
  have unit (q:BlockQuery I J K m) : (∑a:Family I m,Adaptive.detect globalRead (0:BlockWord I J m→ZMod 2) (familyTable a tail) q)
      ≤((survival e)*B)^m := by
    apply (total_hits q tail).trans
    calc
      _ ≤ ∏_i:Fin m,(survival e)*B := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
        (fun i _ => block_price (q.1 i) e fieldSize room)
      _ = _ := by simp
  have price := Adaptive.expected_lower globalRead (0:BlockWord I J m→ZMod 2) (fun a:Family I m => familyTable a tail)
    ((survival e*B)^m) ε unit μ positive P zero (fun a => yes _ (family_nonzero a tail))
  have size : (Fintype.card (Family I m):ℝ)=B^m := by simp [Family,B]
  rw [size,mul_pow] at price
  rw [div_le_iff₀ (pow_pos (survival_pos e) m)]
  apply (le_of_mul_le_mul_right _ (pow_pos bp m))
  nlinarith only [price]

end Paper7.NormalBarrier.FieldProbe

#print axioms Paper7.NormalBarrier.FieldProbe.factored
#print axioms Paper7.NormalBarrier.FieldProbe.adaptive_blocks
