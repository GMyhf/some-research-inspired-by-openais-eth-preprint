import Paper7.PrecisionTransportFirstBit
import Paper7.PrecisionTransportPublicPole

/-! A signed residue has the same lower zero bits as its exact integer
up to its declared width. The all-zero numerator discharges the pole
without testing its private source: this entire file is public. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.FirstBit
open NativeBinary FinitePrecision
open scoped Classical
theorem leading (xs:List Bool) (k:ℕ) (room:k≤xs.length):
    k≤ index_ xs ↔ ∀i < k,xs[i]?=some false:=by
  obtain ⟨length_,before,hit⟩:=record xs
  refine ⟨fun bound i hi=>before i (hi.trans_le bound),?_⟩
  intro all_;by_contra! lt_
  exact Bool.false_ne_true (Option.some.inj ((all_ _ lt_).symm.trans (hit (lt_.trans_le room))))
theorem residue_test (w:ℕ) (z:Word w) (k:ℕ) (room:k≤w):
    k≤ index_ (encode w z) ↔ z.val%2^k=0:=by
  rw [leading _ k (room.trans_eq (encode_length z).symm)]
  have bits (i:ℕ) (hi:i<k):(encode w z)[i]?=some (z.val.testBit i):=by
    change (BitStream.low w z.val [])[i]?=_;rw [low_digits,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hi.trans_le room),List.getElem_ofFn]
  constructor
  · intro all_;apply Nat.eq_of_testBit_eq;intro i;rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
    by_cases lo:i<k
    · rw [decide_eq_true lo,Bool.true_and];exact Option.some.inj ((bits i lo).symm.trans (all_ i lo))
    · rw [decide_eq_false lo,Bool.false_and]
  · intro zero_ i lo;rw [bits i lo]
    have eq_:=congrArg (fun n:ℕ=>n.testBit i) zero_
    simpa only [Nat.testBit_mod_two_pow,Nat.zero_testBit,decide_eq_true lo,Bool.true_and] using congrArg some eq_
theorem integer_test (w:ℕ) (z:ℤ) (k:ℕ) (room:k≤w):
    k≤ index_ (encode w (z:Word w)) ↔ 2^k∣z.natAbs:=by
  rw [residue_test _ _ _ room,←Nat.dvd_iff_mod_eq_zero,←ZMod.natCast_eq_zero_iff,←EffectivePrecision.narrow_val room,map_intCast]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd];exact Int.natCast_dvd
theorem actual_order (w:ℕ) (z:ℤ) (nz:z≠0) (fit:z.natAbs<2^w):
    index_ (encode w (z:Word w))=scan w z.natAbs:=by
  rw [scan_value w _ (Int.natAbs_ne_zero.mpr nz) fit]
  let k:=padicValNat 2 z.natAbs
  have nzero:=Int.natAbs_ne_zero.mpr nz
  have dvd:2^k∣z.natAbs:=(padicValNat_dvd_iff_le nzero).mpr le_rfl
  have small:k<w:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp ((Nat.le_of_dvd (Nat.pos_of_ne_zero nzero) dvd).trans_lt fit)
  have lo:=((record (encode w (z:Word w))).1).trans_eq (encode_length _)
  exact Nat.le_antisymm ((padicValNat_dvd_iff_le nzero).mp ((integer_test w z _ lo).mp le_rfl))
    ((integer_test w z k small.le).mpr dvd)
theorem zero_ (w:ℕ):index_ (encode w (0:Word w))=w:=by
  have h:=(integer_test w 0 w le_rfl).mpr (dvd_zero _)
  rw [Int.cast_zero] at h
  exact Nat.le_antisymm (((record _).1).trans_eq (encode_length _)) h
end Paper7.NativeRow.PublicFile.FirstBit
#print axioms Paper7.NativeRow.PublicFile.FirstBit.actual_order
