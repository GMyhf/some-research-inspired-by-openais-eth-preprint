import Paper7.CircuitOracleUnaryWorld
import Paper7.CircuitOracleLanguage

/-! Every positive witness exponent has its own unary hard language
inside the very same circuit-counting oracle. The lower bound is
for genuine ordinary-machine clocks and a rational constant 1/32
independent of the language and of its witness exponent. -/

namespace Paper7.CircuitLanguages.Relativized.UnaryStage
open Probes Filter

def oracle (a : Exponent) := (CircuitScheme.scheme a.ticks).oracle (completed a)

def language (a : Exponent) (k : ℕ) (x : ReductionLanguages.Input) :=
  (∀i,x.2 i=true) ∧ ∃y : Fin (x.1^k)→Bool,oracle a (raw (row k x.1) (List.ofFn y))=true

theorem row_value (a : Exponent) (n k : ℕ) :
    language a k (unary n) ↔ nonempty (completed a) (row k n) (n^k)=true := by
  constructor
  · rintro ⟨_,y,hit⟩
    rw [oracle,Scheme.raw_bit] at hit
    apply List.any_eq_true.mpr
    exact ⟨ExposedDigit.bitWord _ y,List.mem_finRange _,by simpa [site,Stage.Coding.bits] using hit⟩
  · intro yes
    obtain ⟨i,_,hit⟩ := List.any_eq_true.mp yes
    refine ⟨fun _ => rfl,(ExposedDigit.bitWord (n^k)).symm i,?_⟩
    rw [oracle,Scheme.raw_bit]
    exact hit

theorem exclude_clock (a : Exponent) (k : ℕ) (M : Machine q c) (f : ℕ→ℕ)
    (small : ∀ᶠn in atTop,f n≤a.stageTime (n^(k+1))) :
    ¬DecidesWithin M (oracle a) (language a (k+1)) f := by
  intro ok
  obtain ⟨cutoff,after⟩ := eventually_atTop.1 small
  obtain ⟨n,late,wrong⟩ := diagonal a ⟨q,c,M⟩ k cutoff
  obtain ⟨t,bound,halt,answer⟩ := ok (unary n)
  have timely := bound.trans (after n late)
  have eq : M.execute (oracle a) 0 (M.initial (unary n)) (a.stageTime (n^(k+1)))=
      M.execute (oracle a) 0 (M.initial (unary n)) t := by
    rw [←Nat.add_sub_of_le timely,Machine.execute_add,M.stays _ _ _ _ halt]
  apply wrong
  change M.readout (M.execute (oracle a) 0 (M.initial (unary n)) (a.stageTime (n^(k+1))))=_
  rw [eq]
  exact Bool.eq_iff_iff.mpr (answer.trans (row_value a n (k+1)))

theorem budget (a : Exponent) (k : ℕ) (constant : ℝ) :
    ∀ᶠn : ℕ in atTop,constant*(2:ℝ)^(((n:ℝ)^(((k+1:ℕ):ℝ)*a.alpha))/32)≤(a.stageTime (n^(k+1)):ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_ge constant
  have price : constant≤(2:ℝ)^K := hK.trans (by exact_mod_cast (Nat.lt_two_pow_self.le : K≤2^K))
  have αpos := a.signs.1
  have ppos : (0:ℝ)<((k+1:ℕ):ℝ)*a.alpha := by positivity
  have grow := (tendsto_rpow_atTop ppos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop (32*(K:ℝ))] with n large
  let v := (n:ℝ)^(((k+1:ℕ):ℝ)*a.alpha)
  change 32*(K:ℝ)≤v at large
  have eq : (((n^(k+1):ℕ):ℝ)^a.alpha)=v := by
    rw [Nat.cast_pow,←Real.rpow_natCast (n:ℝ) (k+1),←Real.rpow_mul (Nat.cast_nonneg _)]
  have room := (a.stage_round (n^(k+1))).1
  rw [eq] at room
  have z := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show (K:ℝ)+v/32≤(a.stageExp (n^(k+1)):ℝ) by linarith)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_natCast] at z
  exact (mul_le_mul_of_nonneg_right price (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)).trans (by exact_mod_cast z)

theorem all_powers (a : Exponent) (k : ℕ) (M : Machine q c) (f : ℕ→ℕ) (C : ℝ)
    (fast : ∀ᶠn in atTop,(f n:ℝ)≤C*(2:ℝ)^(((n:ℝ)^(((k+1:ℕ):ℝ)*a.alpha))/32)) :
    ¬DecidesWithin M (oracle a) (language a (k+1)) f := by
  apply exclude_clock
  filter_upwards [fast,budget a k C] with n a b
  exact_mod_cast a.trans b

def half : Exponent := ⟨1,2,by decide,by decide⟩

theorem original (M : Machine q c) (f : ℕ→ℕ) (C : ℝ)
    (fast : ∀ᶠn in atTop,(f n:ℝ)≤C*(2:ℝ)^((n:ℝ)^(4/3:ℝ))) :
    ¬DecidesWithin M (oracle half) (language half 3) f := by
  apply all_powers half 2 M f (max 1 C)
  have savings := (ReductionLanguages.powers_small (by norm_num : (4/3:ℝ)<3/2)).bound (show (0:ℝ)<1/32 by norm_num)
  filter_upwards [fast,savings] with n small margin
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at margin
  have h : (((2+1:ℕ):ℝ)*half.alpha)=3/2 := by norm_num [half,Exponent.alpha]
  rw [h]
  apply small.trans
  apply mul_le_mul (le_max_right _ _) _ (Real.rpow_nonneg (by norm_num) _) ((by norm_num : (0:ℝ)≤1).trans (le_max_left ..))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Paper7.CircuitLanguages.Relativized.UnaryStage
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.all_powers
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.original
