import CrosswalkFull
import CrosswalkTime
import CrosswalkNumeric
import CrosswalkCountWord
import ComparatorInputEndpoint
import ComparatorBinaryFixture24

namespace SharpETH.Crosswalk.Full
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open Paper7.NativeDfsControl.Routines
open SharpETH.Crosswalk.Input
open SharpETH.Fixed.CanonicalDispatch
open Turing
noncomputable section

def CertifiedRun (M : PrimitiveMachine) (ct at_ : Fin M.tapeCount) {n : Nat}
    (F : SAT.CNF (Fin n)) (time : Nat) (cap : Nat) : Prop :=
  ∃ final : LocatedCfg M,
    Trace (locatedStep M) time (locatedInit M (Encoding.encodeCNF F)) final ∧
    final.config.tapes ct = Tape.mk₁ ((countWord (SAT.count F)).map some) ∧
    final.config.tapes at_ = Tape.mk₁ [some (decide (0 < SAT.count F))] ∧
    final.config.state = .inl (decide (0 < SAT.count F)) ∧
    BinaryArithmetic.toNat (countWord (SAT.count F)) = SAT.count F ∧
    (countWord (SAT.count F)).length ≤ n+1 ∧
    ∀ u c, u ≤ time → Trace (locatedStep M) u (locatedInit M (Encoding.encodeCNF F)) c →
      visitedSpace c ≤ cap

private theorem decode_eq_value (w : List Bool) :
    BinaryArithmetic.toNat w = SharpETH.Output.value w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [BinaryArithmetic.toNat, BinaryArithmetic.bitVal, SharpETH.Output.value, ih]

private theorem num_count_le {n : Nat} (F : SAT.CNF (Fin n)) : SAT.count F ≤ 2^n := by
  rw [← SharpETH.Crosswalk.Input.count_eq]
  simpa only [Fintype.card_fin] using SharpETH.Fixed.source_count_le (formulaMap F)

private theorem input_bounds {n : Nat} (F : SAT.CNF (Fin n)) :
    n + 1 ≤ Encoding.formulaBitLength F := by
  exact (by unfold size; simp only [asInput]; omega : n + 1 ≤ size (asInput F)).trans
    (size_le_input_length F)

private theorem counts_regime (R : Routine) {n t W : Nat} (F : SAT.CNF (Fin n))
    (ht : R.takes (Encoding.encodeCNF F) (SharpETH.Output.countWord (SAT.count F)) t W) :
    ∃ v : Nat, v ≤ Native.block R.device.k * t +
        (2 * R.device.k + 18) * (Encoding.formulaBitLength F + 1) ∧
      CertifiedRun (target R) (finalCount R) (finalAnswer R) F v
        ((target R).tapeCount *
          (2 * (W + Native.block R.device.k + 10 * (Encoding.formulaBitLength F + 1) + 7) + 1) +
          (Encoding.formulaBitLength F + 1)) := by
  let x := Encoding.encodeCNF F
  let y := SharpETH.Output.countWord (SAT.count F)
  let X := Encoding.formulaBitLength F + 1
  have hX : 1 ≤ X := by simp [X]
  have hx : x.length ≤ X := by simp [x,X,Encoding.formulaBitLength]
  have hy' := SharpETH.Crosswalk.countWord_length (SAT.count F) n (num_count_le F)
  have hy : y.length ≤ X := hy'.trans ((input_bounds F).trans (Nat.le_succ _))
  obtain ⟨v, f, ticks, trace, state, cnt, ans, space⟩ := primitive_file R x y t W ht
  have ct : y = countWord (SAT.count F) := SharpETH.Crosswalk.count_word_eq _
  have yes : y.any id = decide (0 < SAT.count F) := SharpETH.Crosswalk.countWord_answer _
  have sub : (2 * R.device.k + 8) ≤ (2 * R.device.k + 8) * X :=
    le_mul_of_one_le_right (Nat.zero_le _) hX
  have fee : v ≤ Native.block R.device.k * t + (2*R.device.k + 18) * X := by
    have split : (2*R.device.k + 18) * X = 10 * X + (2*R.device.k+8)*X := by
      calc
        (2*R.device.k + 18) * X = (10 + (2*R.device.k+8)) * X := by congr 1; omega
        _ = _ := Nat.add_mul _ _ _
    rw [split]
    have tt : v ≤ Native.block R.device.k * t + 5*x.length + 5*y.length + R.device.k*2 + 8 := ticks
    omega
  refine ⟨v,fee,f,trace,ct ▸ cnt,yes ▸ ans,yes ▸ state,?_,ct ▸ hy',?_⟩
  · rw [decode_eq_value, ← ct]; exact SharpETH.Crosswalk.value_countWord _
  · intro u c hu tr
    apply (space u c hu tr).trans
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      omega
    · omega

private theorem space_polynomial (a c L B q : Nat) :
    a * (2 * (B * (L+1)^q + c + 10*(L+1) + 7) + 1) + (L+1) ≤
      (a * (2*(B+c+17)+1)+1) * (L+1)^(q+1) := by
  let X := L+1
  let Q := X^(q+1)
  have hX : 1 ≤ X := by simp [X]
  have hxq : X ≤ Q := by
    unfold Q
    rw [pow_succ]
    have hp : 1 ≤ X^q := Nat.one_le_pow _ _ (by omega)
    exact le_mul_of_one_le_left (Nat.zero_le _) hp
  have hpq : X^q ≤ Q := Nat.pow_le_pow_right hX (Nat.le_add_right _ _)
  have hQ : 1 ≤ Q := hX.trans hxq
  change a * (2 * (B * X^q + c + 10*X + 7) + 1) + X ≤
    (a * (2*(B+c+17)+1)+1) * Q
  rw [Nat.add_mul, one_mul, Nat.mul_assoc]
  apply Nat.add_le_add _ hxq
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,one_mul, Nat.mul_assoc]
  apply Nat.add_le_add _ hQ
  apply Nat.mul_le_mul_left
  have hf : c + 7 ≤ (c + 7) * Q := le_mul_of_one_le_right (Nat.zero_le _) hQ
  have hb : B * X^q ≤ B * Q := Nat.mul_le_mul_left _ hpq
  rw [show B+c+17 = B+10+(c+7) by omega,Nat.add_mul,Nat.add_mul]
  omega

private theorem transfer_asymptotic (R : Routine) {p B q n t A : Nat}
    (F : SAT.CNF (Fin n)) (e : ℝ) (he : 0 ≤ e)
    (budget : (t : ℝ) ≤ (A:ℝ)*((Encoding.formulaBitLength F : ℝ)+1)^p*(2:ℝ)^e)
    (ht : R.takes (Encoding.encodeCNF F) (SharpETH.Output.countWord (SAT.count F)) t
      (B*(Encoding.formulaBitLength F+1)^q)) :
    ∃ v : Nat,
      (v : ℝ) ≤ ((Native.block R.device.k : ℝ) * A + (2 * (R.device.k : ℝ) + 18)) *
        ((Encoding.formulaBitLength F : ℝ) + 1)^(p+1)*(2:ℝ)^e ∧
      CertifiedRun (target R) (finalCount R) (finalAnswer R) F v
        (((target R).tapeCount*(2*(B+Native.block R.device.k+17)+1)+1) *
          (Encoding.formulaBitLength F+1)^(q+1)) := by
  obtain ⟨v,hv,f,h1,h2,h3,h4,h5,h6,h7⟩ := counts_regime R F ht
  refine ⟨v,?_,f,h1,h2,h3,h4,h5,h6,?_⟩
  · have hV : (v:ℝ) ≤ (Native.block R.device.k : ℝ)*t +
        (2*(R.device.k:ℝ)+18)*((Encoding.formulaBitLength F:ℝ)+1)^1 := by
      rw [pow_one]
      exact_mod_cast hv
    exact SharpETH.Crosswalk.affine_time_absorption _ _ _ _ _ _ _ p 1
      (by have hh : (0 : ℝ) ≤ (Encoding.formulaBitLength F : ℝ) := Nat.cast_nonneg _; linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) he budget hV
  · intro u c hu tr
    exact (h7 u c hu tr).trans (space_polynomial _ _ _ _ _)

def CountsBothPrimitive (k : Nat) (M : PrimitiveMachine) (ct at_ : Fin M.tapeCount) : Prop :=
  (∃ (A : ℝ) (p B q : Nat) (R E : ℝ), 0 ≤ R ∧ 0 ≤ E ∧
    ∀ (n : Nat) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
      ∃ v : Nat, (v:ℝ) ≤ A*((Encoding.formulaBitLength F:ℝ)+1)^p*
        (2:ℝ)^(E+R*max 0 (generalScale n)) ∧
        CertifiedRun M ct at_ F v (B*(Encoding.formulaBitLength F+1)^q)) ∧
  (∀ δ : Nat, ∃ (A : ℝ) (p B q K : Nat),
    ∀ (n : Nat) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F → F.card ≤ δ*n →
      ∃ v : Nat, (v:ℝ) ≤ A*((Encoding.formulaBitLength F:ℝ)+1)^p*
        (2:ℝ)^(exponent k K (asInput F) (δ:ℝ)) ∧
        CertifiedRun M ct at_ F v (B*(Encoding.formulaBitLength F+1)^q))

theorem sharp_on_primitive (k : Nat) (hk : 2 ≤ k) :
    ∃ (M : PrimitiveMachine) (ct at_ : Fin M.tapeCount), CountsBothPrimitive k M ct at_ := by
  obtain ⟨R, g, f⟩ := sharp_on_comparator_words k hk
  refine ⟨target R, finalCount R, finalAnswer R,?_,?_⟩
  · obtain ⟨A,p,B,q,C,E,hC,hE,gen⟩ := g
    refine ⟨(Native.block R.device.k:ℝ)*A+(2*(R.device.k:ℝ)+18),p+1,
      (target R).tapeCount*(2*(B+Native.block R.device.k+17)+1)+1,q+1,C,E,hC,hE,?_⟩
    intro n F hw
    obtain ⟨t,ht,hr⟩ := gen n F hw
    have e : 0 ≤ E+C*max 0 (generalScale n) := add_nonneg hE (mul_nonneg hC (le_max_left _ _))
    exact transfer_asymptotic R F _ e ht hr
  · intro δ
    obtain ⟨A,p,B,q,K,fix⟩ := f δ
    refine ⟨(Native.block R.device.k:ℝ)*A+(2*(R.device.k:ℝ)+18),p+1,
      (target R).tapeCount*(2*(B+Native.block R.device.k+17)+1)+1,q+1,K,?_⟩
    intro n F hw hm
    obtain ⟨t,ht,hr⟩ := fix n F hw hm
    have he : 0 ≤ exponent k K (asInput F) (δ:ℝ) := by unfold exponent; positivity
    exact transfer_asymptotic R F _ he ht hr

#print axioms sharp_on_primitive
end
end SharpETH.Crosswalk.Full
