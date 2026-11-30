import Paper7.NormalBarrierLiveSupport
import Mathlib.Data.Int.ModEq

/-! Integer representatives of actual terms. A small accumulated value
cannot wrap from the canonical bit. Both separately active lists are
charged when the resulting integer identity enters the Fourier bound. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open DNNF Crossing QuadraticVerifier
variable {V J:Type} [Fintype V] [LinearOrder V] [Fintype J]

structure IntegerTerm (V:Type) [Fintype V] [LinearOrder V] where
  side : Finset V
  left : Cube side→ℤ
  right : Cube ↥(sideᶜ:Finset V)→ℤ

def IntegerTerm.lift (t:IntegerTerm V) : Term V := ⟨t.side,fun z => t.left z,fun z => t.right z⟩
def IntegerTerm.first (t:IntegerTerm V) (z:Cube V) := t.left ((split t.side z).1)
def IntegerTerm.last (t:IntegerTerm V) (z:Cube V) := t.right ((split t.side z).2)
def integralValue (t:J→IntegerTerm V) (z:Cube V) := ∑j,(t j).first z*(t j).last z
def bitZ (G:Graph V) (z:Cube V) : ℤ := if quadratic G (asBool z)=0 then 0 else 1

theorem cast_value (t:J→IntegerTerm V) (z:Cube V) :
    (integralValue t z:ℂ)=value (fun j => (t j).lift) z := by
  simp [integralValue,value,IntegerTerm.lift,IntegerTerm.first,IntegerTerm.last,Term.first,Term.last]

theorem raw_bound (t:J→Term V) (z:Cube V) (A B:ℝ) (T:ℕ) (a:0≤A) (b:0≤B)
    (f:∀j,‖(t j).first z‖≤A) (g:∀j,‖(t j).last z‖≤B) (n:live (fun j => (t j).first) z≤T) :
    ‖value t z‖≤T*A*B := by
  let K := Finset.univ.filter (fun j => (t j).first z≠0)
  have restrict : value t z=∑j∈K,(t j).first z*(t j).last z := by
    apply (Finset.sum_subset (Finset.subset_univ K) _).symm
    intro j _ no
    have zero : (t j).first z=0 := by simpa [K] using no
    rw [zero,zero_mul]
  rw [restrict]
  calc
    _ ≤ ∑j∈K,‖(t j).first z*(t j).last z‖ := norm_sum_le _ _
    _ ≤ ∑_j∈K,A*B := Finset.sum_le_sum (fun j _ => by rw [norm_mul]; exact mul_le_mul (f _) (g _) (norm_nonneg _) a)
    _ = (K.card:ℝ)*(A*B) := by simp
    _ ≤ (T:ℝ)*(A*B) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) (mul_nonneg a b)
    _ = _ := by ring

theorem unwrap {s b:ℤ} (p:ℕ) (bit:b=0 ∨ b=1) (small:|(s:ℝ)|<(2:ℝ)^p-1)
    (congruent:s ≡ b [ZMOD (2:ℤ)^p]) : s=b := by
  have hi : |s|<(2:ℤ)^p-1 := by exact_mod_cast small
  have hb : |b|≤1 := by rcases bit with rfl|rfl <;> decide
  have abslt : |b-s|<(2:ℤ)^p := (abs_sub _ _).trans_lt (by linarith)
  have natlt : (b-s).natAbs<((2:ℤ)^p).natAbs := by
    rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by positivity : 0≤(2:ℤ)^p)]
    exact abslt
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs congruent.dvd natlt)).symm

theorem precision_tradeoff [Nonempty J] (G:Graph V) (t:J→IntegerTerm V) (p T:ℕ) (A B:ℝ)
    (a:0≤A) (b:0≤B) (f:∀j z,|((t j).first z:ℝ)|≤A) (g:∀j z,|((t j).last z:ℝ)|≤B)
    (ca:∀z,(Finset.univ.filter (fun j => (t j).first z≠0)).card≤T)
    (cb:∀z,(Finset.univ.filter (fun j => (t j).last z≠0)).card≤T)
    (residue:∀z,integralValue t z ≡ bitZ G z [ZMOD (2:ℤ)^p]) :
    min ((2:ℝ)^p-1) ((Real.sqrt ((2:ℝ)^minRank G (fun j => (t j).lift))-1)/2)≤T*A*B := by
  by_cases h:(2:ℝ)^p-1≤T*A*B
  · exact (min_le_left ..).trans h
  let c (j:J) := (t j).lift
  have f' (j:J) (z:Cube V) : ‖(c j).first z‖≤A := by
    change ‖((t j).first z:ℂ)‖≤_; rw [Complex.norm_intCast]; exact f j z
  have g' (j:J) (z:Cube V) : ‖(c j).last z‖≤B := by
    change ‖((t j).last z:ℂ)‖≤_; rw [Complex.norm_intCast]; exact g j z
  have ca' (z:Cube V) : live (fun j => (c j).first) z≤T := by
    change (Finset.univ.filter (fun j => ((t j).first z:ℂ)≠0)).card≤T
    simpa only [Int.cast_ne_zero] using ca z
  have cb' (z:Cube V) : live (fun j => (c j).last) z≤T := by
    change (Finset.univ.filter (fun j => ((t j).last z:ℂ)≠0)).card≤T
    simpa only [Int.cast_ne_zero] using cb z
  apply (min_le_right ..).trans (exact_bounded G c A B T a b f' g' ca' cb' _)
  intro z
  have small := (raw_bound c z A B T a b (fun j => f' j z) (fun j => g' j z) (ca' z)).trans_lt (lt_of_not_ge h)
  rw [show value c z=(integralValue t z:ℂ) from (cast_value t z).symm,Complex.norm_intCast] at small
  have eq := unwrap p (s := integralValue t z) (b := bitZ G z) (by by_cases zero:quadratic G (asBool z)=0 <;> simp [bitZ,zero]) small (residue z)
  rw [←cast_value t z,eq]
  by_cases zero:quadratic G (asBool z)=0 <;> simp [bitZ,target,zero]

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.precision_tradeoff
