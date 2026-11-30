import Paper7.NormalBarrierQuotientWalshCompareFile
import Paper7.NormalBarrierQuotientWalshPeriodTest

/-! Physical comparison flags detect the ordinary integer support of a
Boolean Walsh transform and the genuine periods of the support transform. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords
open FinitePrecision QuadraticVerifier TraceSlices FastWalsh
open scoped Classical

theorem clean (same f : Bool) (xs : List (Bool×Bool)) :
    compare_ same f xs=false ↔ f=false ∧ ∀v∈xs,diff same v.1 v.2=false := by
  induction xs generalizing f with
  | nil => simp [compare_]
  | cons v xs ih =>
    change compare_ same (f || diff same v.1 v.2) xs=false ↔ _
    rw [ih];simp [and_assoc]

theorem examined (same : Bool) (k : ℕ) (z r : ℤ) :
    edited same (row k z r)=false ↔ ∀i : Fin (k+1),diff same (bit (k+1) z i) (bit (k+1) r i)=false := by
  rw [edited,clean,row_bits]
  simp only [true_and]
  constructor
  · intro h i;exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h v hv;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv;exact h i

theorem bits_equal (w : ℕ) (z r : ℤ) :
    (∀i : Fin w, bit w z i=bit w r i) ↔ (z:Word w)=(r:Word w) := by
  constructor
  · intro all_
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i<w
    · exact all_ ⟨i,small⟩
    · have room : 2^w≤2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt small)
      rw [Nat.testBit_lt_two_pow ((ZMod.val_lt (z:Word w)).trans_le room),
        Nat.testBit_lt_two_pow ((ZMod.val_lt (r:Word w)).trans_le room)]
  · intro h i;unfold bit;rw [h]

theorem flag_off (k : ℕ) (z r : ℤ) :
    winner false (row k z r)=decide ((z:Word (k+1))≠0) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change edited false (row k z r)=true ↔ _
  rw [←Bool.not_eq_false,examined]
  have zero (i : Fin (k+1)) : bit (k+1) (0:ℤ) i=false := by simp [bit]
  simp only [diff,Bool.false_eq_true,if_false]
  exact not_congr (by simpa only [zero,Int.cast_zero] using bits_equal (k+1) z 0)

theorem flag_same (k : ℕ) (z r : ℤ) :
    winner true (row k z r)=decide ((z:Word (k+1))=(r:Word (k+1))) := by
  apply Bool.eq_iff_iff.mpr
  change (!edited true (row k z r))=true ↔ _
  rw [Bool.not_eq_true',decide_eq_true_eq,examined,←bits_equal]
  apply forall_congr'
  intro i
  generalize bit (k+1) z i=a
  generalize bit (k+1) r i=b
  cases a <;> cases b <;> decide

theorem cube_head (k : ℕ) : ∃ xs : List (X k), cube k=0::xs := by
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨xs,eq_⟩ := ih
    have first_ : (@Fin.cons k (fun _ => F) (0:F) (0:X k))=(0:X (k+1)) := by funext i;refine Fin.cases rfl (fun j => ?_) i;rfl
    refine ⟨xs.map (Fin.cons 0)++(0::xs).map (Fin.cons 1),?_⟩
    rw [cube,eq_,List.map_cons,first_,List.cons_append]

def coeffs (h : X k → Bool) := (cube k).map (coefficient (indicator h))
def first_ (h : X k → Bool) := coefficient (indicator h) 0
def flags (same : Bool) (h : X k → Bool) := bitmap same k (coeffs h) (first_ h)

theorem support_file (h : X k → Bool) : flags false h = (cube k).map (PeriodTest.support h) := by
  simp only [flags,bitmap,coeffs,List.map_map];apply List.map_congr_left
  intro v _;rw [Function.comp_apply,flag_off]
  apply Bool.eq_iff_iff.mpr;simpa only [PeriodTest.support,decide_eq_true_eq] using IntegerFile.nonzero h v

theorem periods_file (h : X k → Bool) :
    flags true (PeriodTest.support h) = (cube k).map (fun u => decide (u∈periods h)) := by
  simp only [flags,bitmap,coeffs,List.map_map];apply List.map_congr_left
  intro v _;rw [Function.comp_apply,flag_same]
  apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using PeriodTest.period h v

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.support_file
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.periods_file
