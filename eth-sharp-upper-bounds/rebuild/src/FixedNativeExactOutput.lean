import NativeCountValue
import FixedCountPost
import SharpFixedConcreteCountWord

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl.Files Paper7.CircuitLanguages.Preparation
open Concrete Incidence NativeIncidence
open scoped Classical

theorem native_value_with_unused {n : ℕ} {F : Formula (Fin n)}
    (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n)
    (desc : List Bool) :
    let h := (countingJob (input cs hd hc hn) desc (emittedKind cs)).job
    2^(unusedCount F) * SharpETH.Output.value h.answer = sourceCount F := by
  intro h
  let c : ℕ := Fintype.card {w : (Wire F→Bool) // graphOK F w}
  have f : sourceCount F = c*2^(unusedCount F) := count_unused_factor F
  have q : c ≤ sourceCount F := f.symm ▸ Nat.le_mul_of_pos_right c (Nat.two_pow_pos _)
  have s : sourceCount F ≤ 2^n := by simpa only [Fintype.card_fin] using source_count_le F
  have b : c < 2^(n+1) := q.trans_lt (s.trans_lt (by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega))
  have hword : h.answer = NativeBinary.encode (n+1) (h.arr 0 0) :=
    (actual_D1_count_word cs hd hc hn desc).2.1
  have hcoef : h.arr 0 0 = (c : FinitePrecision.Word (n+1)) :=
    exact_counts_at_native_root cs hd hc hn desc
  rw [hword,SharpETH.Output.encoded_value,hcoef,ZMod.val_natCast,Nat.mod_eq_of_lt b,mul_comm,←f]

/-- Legitimate native postprocessor from the actual D1 coefficient file and
an actually measured unary absent-input count. The factor is applied once;
the proof is about the full natural number, not only its residue. -/
theorem exact_native_count_printer {α : Type} (src : α→Word)
    (n : α→ℕ) (F : (i : α)→Formula (Fin (n i))) (desc : α→Word)
    (cs : (i : α)→List (F i)) (hd : ∀ i, (cs i).Nodup)
    (hc : ∀ i (C : F i), C∈cs i) (hn : ∀ i, 0<n i)
    (unused : Prints src (fun i => tally (unusedCount (F i))))
    (coefficient : Prints src (fun i =>
      (countingJob (input (cs i) (hd i) (hc i) (hn i)) (desc i) (emittedKind (cs i))).job.answer)) :
    Prints src (fun i => SharpETH.Output.countWord (sourceCount (F i))) := by
  apply (SharpETH.Ordinary.shifted_count_printer _ _ _ unused coefficient).congr
  intro i
  rw [native_value_with_unused (cs i) (hd i) (hc i) (hn i) (desc i)]

#print axioms native_value_with_unused
#print axioms exact_native_count_printer
end SharpETH.Fixed.ConcreteNative
