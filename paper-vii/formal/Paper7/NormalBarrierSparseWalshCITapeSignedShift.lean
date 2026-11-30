import Paper7.NormalBarrierSparseWalshCITapeSignedResize

/-! Dropping low little-endian bits of a sufficiently wide signed
word computes Euclidean division by the corresponding power of two,
at every integer input, including negative nonmultiples. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SignedTape
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers

theorem emod_ediv (z p q:ℤ) (hp:0<p):(z%(p*q))/p=(z/p)%q := by
  rw [Int.emod_def z (p*q),Int.emod_def (z/p) q,Int.ediv_ediv hp.le,mul_assoc p q,Int.sub_mul_ediv_left _ _ hp.ne']

theorem high (lo hi:ℕ) (z:ℤ):(z:FinitePrecision.Word (lo+hi)).val/2^lo=
    ((z/(2:ℤ)^lo:ℤ):FinitePrecision.Word hi).val := by
  apply Int.ofNat_inj.mp
  change (((z:FinitePrecision.Word (lo+hi)).val/2^lo:ℕ):ℤ)=_
  rw [Int.natCast_ediv,ZMod.val_intCast,ZMod.val_intCast]
  push_cast
  rw [pow_add,emod_ediv _ _ _ (by positivity)]
def low (lo hi:ℕ) (z:ℤ):=BitStream.low lo (z:FinitePrecision.Word (lo+hi)).val []
theorem split (lo hi:ℕ) (z:ℤ):SignedGroup.word (lo+hi) z=
    low lo hi z++SignedGroup.word hi (z/(2:ℤ)^lo) := by
  change BitStream.low (lo+hi) (z:FinitePrecision.Word (lo+hi)).val []=_;rw [NativeBinaryGeometrySplit.low_split,high];rfl

theorem divPow {α:Type} {s:α→Word} {lo hi:α→ℕ} {z:α→ℤ} (old:N s lo) (width:N s hi)
    (raw:Words.Out s (fun x=>lo x+hi x) z):Words.Out s hi (fun x=>z x/(2:ℤ)^(lo x)) := by
  let left:=fun x=>low (lo x) (hi x) (z x)
  let right:=fun x=>SignedGroup.word (hi x) (z x/(2:ℤ)^(lo x))
  have left_size:N s (fun x=>(left x).length):=old.congr (fun x=>by simp [left,low,BitStream.low_length])
  have right_size:N s (fun x=>(right x).length):=width.congr (fun x=>by simp [right,SignedGroup.word,encode_length])
  have data:Computes s (fun x=>left x++(right x++[])):=by
    apply raw.congr;intro x;rw [List.append_nil];exact split _ _ _
  exact between left_size right_size data

end Paper7.NormalBarrier.SparseWalshCI.SignedTape
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedTape.divPow

