import NativeCountedRun
import CompactNativeRun
import Paper7.NewtonDenseRadix

/-! Read the native coordinate itself and prove the scalar agreement
from ordered local coefficients, not an externally supplied answer. -/
set_option maxHeartbeats 1600000

noncomputable section
namespace Paper7.DiagonalCompose
open DefinitionalCNF NativeDfsActive.Direct
open CP131.DiagonalRaw
open PermissionDiagonalSource

theorem nominal_power_zero (w : Nat) : (2 : FinitePrecision.Word w)^(w+1)=0 := by
  have h : (2 : FinitePrecision.Word w)^w=0 := by
    change (2 : ZMod (2^w))^w=0
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
  simp [pow_succ,h]

theorem collapse_without_rank_cap {V : Type} [Fintype V] [DecidableEq V]
    (G : CNF V) (j w rank : Nat) (full : Bool) :
    NativeNetwork.contraction (compactWordNet G j w full) =
      if full then PermissionDiagonalProbe.probe G j w
      else PermissionDiagonalOriginal.word G j w rank := by
  rw [compactWordNet_value]
  cases full
  · simp only [Bool.false_eq_true, if_false]
    rw [weightedNetwork_value, PermissionDiagonalOriginal.physical]
    simp only [padScale, Bool.false_eq_true, if_false, mul_assoc]
  · have q := collapsed_value G j w w true (nominal_power_zero w)
    simp only [if_true] at q ⊢
    exact q


theorem physical_scalar_from_rows {n : Nat} (h : Problem) (F : CNF (Fin n))
    (rank p H dt : Nat) (full : Bool)
    (width : h.g.p=sourceWidth (CNFCloning.encode F) (n+1) p H dt)
    (one : h.g.ell=1)
    (rows : OrderedRows h (compactWordNet (CNFCloning.encode F) (n+1) h.g.p full)) :
    NativeBackend.Matches h F rank p H dt full := by
  have actualBytes := direct_scalar_answer h one
  rw [ordered_contraction h _ rows,
    collapse_without_rank_cap (CNFCloning.encode F) (n+1) h.g.p rank full] at actualBytes
  have rhs :
      NativeBinary.encode h.g.p (if full then PermissionDiagonalProbe.probe (CNFCloning.encode F) (n+1) h.g.p
          else PermissionDiagonalOriginal.word (CNFCloning.encode F) (n+1) h.g.p rank) =
      returned F rank p H dt full := by
    unfold returned reply
    generalize h.g.p=w at width ⊢
    rw [width]
  rw [rhs] at actualBytes
  have oneWord : h.answer=NativeBinary.encode h.g.p (h.arr 0 0) := by
    change (List.range h.g.ell).flatMap _=_
    rw [one]
    simp
  rw [oneWord] at actualBytes
  refine ⟨width,one,?_⟩
  have whole := congrArg (DenseNewton.AddressArithmetic.readWord h.g.p) actualBytes
  change DenseNewton.AddressArithmetic.readWord h.g.p (BitStream.low h.g.p (h.arr 0 0).val []) =
    DenseNewton.AddressArithmetic.readWord h.g.p (BitStream.low
       (sourceWidth (CNFCloning.encode F) (n+1) p H dt)
       (reply F rank p H dt full).val []) at whole
  have a : (h.arr 0 0).val < 2^h.g.p := ZMod.val_lt _
  have b : (reply F rank p H dt full).val < 2^h.g.p := by
    rw [width]
    exact ZMod.val_lt _
  have frameEq : BitStream.low (sourceWidth (CNFCloning.encode F) (n+1) p H dt)
      (reply F rank p H dt full).val [] = BitStream.low h.g.p (reply F rank p H dt full).val [] :=
    congrArg (fun bits => BitStream.low bits (reply F rank p H dt full).val []) width.symm
  rw [DenseNewton.AddressArithmetic.read_low _ _ a, frameEq,
    DenseNewton.AddressArithmetic.read_low _ _ b] at whole
  exact whole

#print axioms nominal_power_zero
#print axioms collapse_without_rank_cap
#print axioms physical_scalar_from_rows
end Paper7.DiagonalCompose
