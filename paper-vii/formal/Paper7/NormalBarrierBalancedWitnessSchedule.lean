import Paper7.NormalBarrierBalancedWitnessBuckets
import Paper7.NormalBarrierBalancedWitnessCircuit
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Order.Interval.Finset.Fin

/-! The actual cubic-sized list schedule. Affine permutations are counted
by their origin and the images of a basis under their linear part; quadratic
backgrounds are counted by their genuine degree-at-most-two ANF tables. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessSampling
open QuadraticVerifier
open scoped BigOperators Classical

def setWord (w : ℕ) : Finset (Fin w) ≃ Minimax.Word w where
  toFun U i := decide (i∈U)
  invFun x := Finset.univ.filter (fun i => x i=true)
  left_inv U := by ext; simp
  right_inv x := by funext i; simp

def coordinates (w : ℕ) := (setWord w).trans (BalancedWitness.wordField w)

abbrev Affine (w : ℕ) := X w ≃ᵃ[F] X w

def affineCode (e : Affine w) : X w × (Fin w → X w) :=
  (e 0, fun i => e.linear (Pi.basisFun F (Fin w) i))

theorem code_injective (w : ℕ) : Function.Injective (affineCode (w := w)) := by
  intro e f same
  have origin := congrArg Prod.fst same
  have columns := congrArg Prod.snd same
  have eq : e.linear.toLinearMap = f.linear.toLinearMap :=
    (Pi.basisFun F (Fin w)).ext (fun i => congrFun columns i)
  apply AffineEquiv.ext
  intro x
  have a := e.map_vadd 0 x
  have b := f.map_vadd 0 x
  change e (x+0) = e.linear x + e 0 at a
  change f (x+0) = f.linear x + f 0 at b
  rw [add_zero] at a b
  rw [a,b,show e.linear x = f.linear x from DFunLike.congr_fun eq x,show e 0 = f 0 from origin]

local instance (w : ℕ) : Fintype (Affine w) := Fintype.ofInjective affineCode (code_injective w)

theorem affine_count (w : ℕ) : Fintype.card (Affine w) ≤ 2^(w+w*w) := by
  have n := Fintype.card_le_of_injective _ (code_injective w)
  simpa only [Fintype.card_prod,card_cube,Fintype.card_fun,Fintype.card_fin,←pow_mul,←pow_add] using n

def relabel (e : Affine w) : Equiv.Perm (Finset (Fin w)) :=
  (coordinates w).trans (e.toEquiv.trans (coordinates w).symm)

abbrev Mask (w : ℕ) := {c : Finset (Fin w) → F // degreeAtMost 2 c ∧ ∃z, anf c z≠0}

local instance (w : ℕ) : Fintype (Mask w) := Fintype.ofFinite _

def low (w : ℕ) := (Finset.univ : Finset (Finset (Fin w))).filter (fun s => s.card≤2)

theorem mask_count (w : ℕ) : Fintype.card (Mask w) ≤ 2^(1+w+w.choose 2) := by
  let read (c : Mask w) (s : low w) := c.val s.val
  have inj : Function.Injective read := by
    intro c q eq
    apply Subtype.ext; funext s
    by_cases h : s.card≤2
    · exact congrFun eq ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    · rw [c.property.1 s (by omega),q.property.1 s (by omega)]
  have cap := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_coe,ZMod.card] at cap
  apply cap.trans (Nat.pow_le_pow_right (by decide : 0<2) ?_)
  let P := (Finset.univ : Finset (Fin w))
  have sub : low w ⊆ (P.powersetCard 0 ∪ P.powersetCard 1) ∪ P.powersetCard 2 := by
    intro s hs
    have h := (Finset.mem_filter.mp hs).2
    have cases : s.card=0 ∨ s.card=1 ∨ s.card=2 := by omega
    have small := Finset.subset_univ s
    rcases cases with eq | eq | eq
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨small,eq⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨small,eq⟩))
    · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨small,eq⟩)
  have outer := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have inner := Finset.card_union_le (P.powersetCard 0) (P.powersetCard 1)
  simp only [P,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,Nat.choose_zero_right,Nat.choose_one_right] at outer inner
  omega

def prefixLength (w : ℕ) := Nat.clog 2 (w^3)

private theorem cubic_fits (w : ℕ) (hw : 256 ≤ w) : w^3 ≤ 2^(w-1) := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have f : 4≤n := by omega
    have step : (n+1)^3 ≤ 2*n^3 := by
      nlinarith only [Nat.mul_le_mul_right (n*n) f,Nat.mul_le_mul_right n f,hn]
    apply step.trans
    have e : n+1-1 = (n-1)+1 := by omega
    calc
      2*n^3 ≤ 2*2^(n-1) := Nat.mul_le_mul_left _ ih
      _ = 2^(n+1-1) := by rw [e,pow_succ' (2:ℕ)]

theorem schedule (w : ℕ) (hw : 256 ≤ w) :
    prefixLength w < w ∧ w^3 ≤ 2^prefixLength w ∧ 2^prefixLength w ≤ 2*w^3 := by
  have large : 1<w^3 := by nlinarith only [hw,Nat.mul_le_mul_right (w*w) hw,Nat.mul_le_mul_right w hw]
  have pos : 0 < prefixLength w := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using large)
  have e : prefixLength w = (prefixLength w-1)+1 := by omega
  refine ⟨?_,Nat.le_pow_clog (by decide) _,?_⟩
  · have := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (cubic_fits w hw)
    change Nat.clog 2 (w^3) < w; omega
  · conv_lhs => enter [2]; rw [e]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.pow_pred_clog_lt_self (by decide) large).le)

def suffix (w : ℕ) (small : prefixLength w<w) : Finset (Fin w) :=
  (Finset.Iio (⟨prefixLength w,small⟩ : Fin w))ᶜ

theorem suffix_counts (w : ℕ) (small : prefixLength w<w) :
    (suffix w small)ᶜ.card = prefixLength w ∧ (suffix w small).card = w-prefixLength w := by
  simp [suffix,Fin.card_Iio,Finset.card_compl]

theorem room_for_all (w : ℕ) (hw : 256≤w) :
    (Fintype.card (Affine w × Mask w):ℝ)*Real.exp (-(2:ℝ)^(prefixLength w)/32) < 1/2 := by
  let k := (w+w*w) + (1+w+w.choose 2)
  have cnt : Fintype.card (Affine w × Mask w) ≤ 2^k := by
    rw [Fintype.card_prod,show 2^k=2^(w+w*w)*2^(1+w+w.choose 2) from pow_add ..]
    exact Nat.mul_le_mul (affine_count _) (mask_count _)
  have choose : w.choose 2 ≤ w*w := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left w (Nat.sub_le _ _))
  have gap : 32*(k+1) ≤ w^3 := by
    dsimp [k]
    nlinarith only [choose,Nat.mul_le_mul_right (w*w) hw,Nat.mul_le_mul_right w hw,hw]
  have floor := (schedule w hw).2.1
  have gapR : (32:ℝ)*(k+1) ≤ (2:ℝ)^(prefixLength w) := by exact_mod_cast gap.trans floor
  have two : (2:ℝ)<Real.exp 1 := by linarith only [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]
  have power : (2:ℝ)^k ≤ Real.exp (k:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) two.le k
    simpa only [←Real.exp_nat_mul,mul_one] using h
  have asReal : (Fintype.card (Affine w × Mask w):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast cnt
  calc
    _ ≤ Real.exp (k:ℝ)*Real.exp (-(2:ℝ)^prefixLength w/32) :=
      mul_le_mul_of_nonneg_right (asReal.trans power) (Real.exp_pos _).le
    _ = Real.exp ((k:ℝ) - 2^prefixLength w/32) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ < _ := by rw [Real.exp_neg,←one_div,div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<2)]; simpa using two

theorem affine_quadratic_buckets (w : ℕ) (hw : 256≤w) :
    let A := suffix w (schedule w hw).1
    ∃ W : Finset (Finset (Fin w)), W.card ≤ 2*w^3 ∧
      ∀ (e : Affine w) (q : Mask w), ∃ j ⊆ Aᶜ, ∃ s ⊆ A, anf q.val (j∪s)≠0 ∧
        A.card-2 ≤ 2*(A.card-s.card) ∧ ∀ k ⊆ A, (relabel e).symm (j∪k) ∈ W ↔ k=s := by
  let A := suffix w (schedule w hw).1
  have ac := (suffix_counts w (schedule w hw).1).1
  change Aᶜ.card = _ at ac
  obtain ⟨W,low,all⟩ := one_list (T := Affine w × Mask w) A
    (fun t => relabel t.1) (fun t => t.2.val) 2 le_rfl
    (fun t => t.2.property.1) (fun t => t.2.property.2) (by rw [ac]; exact room_for_all w hw)
  rw [ac] at low
  exact ⟨W,low.trans (schedule w hw).2.2,fun e q => all (e,q)⟩

def unitCoeff (w : ℕ) (T : Finset (Fin w)) : F := if T=∅ then 1 else 0

theorem unit_eval (z : Finset (Fin w)) : anf (unitCoeff w) z=1 := by
  classical
  simp [anf,unitCoeff]

theorem unit_degree (w : ℕ) : degreeAtMost 0 (unitCoeff w) := by
  intro T h
  exact if_neg (Finset.card_pos.mp h).ne_empty

def unitMask (w : ℕ) : Mask w :=
  ⟨unitCoeff w, fun T h => unit_degree w T (by omega), ∅, by rw [unit_eval]; decide⟩

theorem affine_joint_buckets (w : ℕ) (hw : 256≤w) :
    let A := suffix w (schedule w hw).1
    ∃ W : Finset (Finset (Fin w)), W.Nonempty ∧ W.card ≤ 2*w^3 ∧
      (∀ e : Affine w, ∃ j ⊆ Aᶜ, ∃ s ⊆ A, A.card ≤ 2*(A.card-s.card) ∧
        ∀ k ⊆ A, (relabel e).symm (j∪k)∈W ↔ k=s) ∧
      (∀ (e : Affine w) (q : Mask w), ∃ j ⊆ Aᶜ, ∃ s ⊆ A, anf q.val (j∪s)≠0 ∧
        A.card-2 ≤ 2*(A.card-s.card) ∧ ∀ k ⊆ A, (relabel e).symm (j∪k)∈W ↔ k=s) := by
  let A := suffix w (schedule w hw).1
  let d (t : Affine w × Mask w) : ℕ := if degreeAtMost 0 t.2.val then 0 else 2
  have deg (t : Affine w × Mask w) : degreeAtMost (d t) t.2.val := by
    dsimp only [d]
    split_ifs with h
    · exact h
    · exact t.2.property.1
  have low (t : Affine w × Mask w) : d t≤2 := by dsimp only [d]; split_ifs <;> decide
  have ac := (suffix_counts w (schedule w hw).1).1
  change Aᶜ.card = _ at ac
  obtain ⟨W,size,all⟩ := one_list_family (T := Affine w × Mask w) A
    (fun t => relabel t.1) (fun t => t.2.val) d low deg
    (fun t => t.2.property.2) (by rw [ac]; exact room_for_all w hw)
  have plain (e : Affine w) :
      ∃ j ⊆ Aᶜ, ∃ s ⊆ A, A.card ≤ 2*(A.card-s.card) ∧
        ∀ k ⊆ A, (relabel e).symm (j∪k)∈W ↔ k=s := by
    obtain ⟨j,hj,s,hs,_,zeros,one⟩ := all (e,unitMask w)
    exact ⟨j,hj,s,hs,by simpa only [d,unitMask,if_pos (unit_degree w),Nat.sub_zero] using zeros,one⟩
  have nonempty : W.Nonempty := by
    obtain ⟨j,_,s,hs,_,iff⟩ := plain (AffineEquiv.refl F _)
    exact ⟨_,(iff s hs).mpr rfl⟩
  rw [ac] at size
  refine ⟨W,nonempty,size.trans (schedule w hw).2.2,plain,?_⟩
  intro e q
  obtain ⟨j,hj,s,hs,hit,zeros,one⟩ := all (e,q)
  exact ⟨j,hj,s,hs,hit,(Nat.sub_le_sub_left (low (e,q)) _).trans zeros,one⟩

end Paper7.NormalBarrier.WitnessSampling

#print axioms Paper7.NormalBarrier.WitnessSampling.affine_count
#print axioms Paper7.NormalBarrier.WitnessSampling.mask_count
#print axioms Paper7.NormalBarrier.WitnessSampling.affine_quadratic_buckets

#print axioms Paper7.NormalBarrier.WitnessSampling.affine_joint_buckets
