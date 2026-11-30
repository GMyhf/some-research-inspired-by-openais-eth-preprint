import Paper7.NormalBarrierQuotientWalshHalves
import Paper7.NormalBarrierWalshPhysicalOrder
import Paper7.NormalBarrierQuotientSpectrum

/-! The marked words at successive physical stages represent the actual
integer Walsh sums. A width of k+1 detects every nonzero final coefficient. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.IntegerFile
open QuadraticVerifier TraceSlices FastWalsh FinitePrecision

def entry_ (w : ℕ) (z : ℤ) := Interleave.tag true (NativeBinary.encode w (z : Word w))
def pack (w : ℕ) (zs : List ℤ) := zs.flatMap (entry_ w)
def castPairs (w : ℕ) (zs : List (ℤ × ℤ)) :=
  zs.map (fun xy => ((xy.1 : Word w),(xy.2 : Word w)))

theorem digits (w x y : ℕ) (s : Bool) :
    (word w x y s).map left = Interleave.tag s (BitStream.low w x []) ∧
    (word w x y s).map right = Interleave.tag s (BitStream.low w y []) := by
  induction w generalizing x y s with
  | zero => exact ⟨rfl,rfl⟩
  | succ w ih =>
    obtain ⟨a,b⟩ := ih (x/2) (y/2) false
    simp only [word,List.map_cons,BitStream.low,Interleave.tag,a,b,left,right,and_self]

theorem halves (n : ℕ) (zs : List (ℤ × ℤ)) :
    Direct.firstHalf n (castPairs (n+1) zs) = pack (n+1) (zs.map Prod.fst) ∧
    Direct.secondHalf n (castPairs (n+1) zs) = pack (n+1) (zs.map Prod.snd) := by
  induction zs with
  | nil => exact ⟨rfl,rfl⟩
  | cons xy zs ih =>
    let a : Word (n+1) := xy.1
    let b : Word (n+1) := xy.2
    obtain ⟨l,r⟩ := digits (n+1) a.val b.val true
    change ((word (n+1) a.val b.val true ++ _).map left = _++_) ∧
      ((word (n+1) a.val b.val true ++ _).map right = _++_)
    rw [List.map_append,List.map_append,l,r]
    exact ⟨congrArg (_++·) ih.1,congrArg (_++·) ih.2⟩

theorem source (n : ℕ) (fs : List (X (d+1) → ℤ)) :
    Direct.file n (castPairs (n+1) (pairs fs)) = pack (n+1) (table fs) := by
  rw [Direct.file,(halves n (pairs fs)).1,(halves n (pairs fs)).2,table_split]
  simp only [pack,List.flatMap_append]
theorem arithmetic (n : ℕ) (zs : List (ℤ × ℤ)) :
    Interleave.answer n (castPairs (n+1) zs) =
      pack (n+1) (zs.flatMap (fun xy => [xy.1+xy.2,xy.1-xy.2])) := by
  simp [Interleave.answer,castPairs,pack,List.flatMap_map,List.flatMap_assoc,entry_]
theorem target (n : ℕ) (fs : List (X (d+1) → ℤ)) :
    Interleave.answer n (castPairs (n+1) (pairs fs)) = pack (n+1) (table (expand fs)) := by
  rw [arithmetic,next_table]

theorem integral_bound (h : X k → Bool) (v : X k) :
    |coefficient (indicator h) v| ≤ (2:ℤ)^k := by
  classical
  unfold coefficient
  calc
    _ ≤ ∑ x : X k, |indicator h x * phase (dot v x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : X k, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      simp only [indicator,phase]
      split <;> split <;> norm_num
    _ = _ := by simp

theorem nonzero (h : X k → Bool) (v : X k) :
    (coefficient (indicator h) v : Word (k+1)) ≠ 0 ↔ coefficient (indicator h) v ≠ 0 := by
  have bound := integral_bound h v
  let z := coefficient (indicator h) v
  have inject : (z : Word (k+1)) = 0 → z = 0 := by
    intro zero
    have divides := (ZMod.intCast_zmod_eq_zero_iff_dvd z (2^(k+1))).mp zero
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides
    have bigger : |z| < (2:ℤ)^(k+1) := by
      rw [pow_succ]
      have positive : 0 < (2:ℤ)^k := by positivity
      change |z| ≤ (2:ℤ)^k at bound
      omega
    have numeric : (z.natAbs:ℤ) < (2:ℤ)^(k+1) := by simpa only [Int.natCast_natAbs] using bigger
    exact_mod_cast numeric
  exact ⟨fun nz z0 => nz (by rw [z0]; simp),mt inject⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.IntegerFile

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.IntegerFile.source
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.IntegerFile.target
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.IntegerFile.nonzero
