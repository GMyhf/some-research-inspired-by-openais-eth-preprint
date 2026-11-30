import Paper7.GlobalParityModulusSelection

/-! Raw point and dual words for the field represented by the selected GB6
modulus. The point, every square-and-multiply operation, and the final mask
all use this same quotient. -/
namespace Paper7.GlobalParityModulusSamples
open GlobalParityExactDegree GlobalParityModulusSelection GlobalParityRawSamples
open GlobalParityTowerPower GlobalParityCoordinates GlobalParityFourTrials
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis
open NormalBarrier.TraceSlices
open scoped Classical

noncomputable local instance {L : Type} [Field L] [Fintype L] [Algebra (ZMod 2) L] :
    Fintype (GlobalParityDualSampling.Dual L) := GlobalParityDualSampling.dualFinite

abbrev Raw (m : ℕ) := Bits m × Bits m
abbrev K (v : Row (n+1)) := AdjoinRoot (divisor v)

def powers (v z : Row (n+1)) : List Bool → Row (n+1)
  | [] => oneWord n
  | b::w =>
    let prior := powers v z w
    let square := (multiply v prior prior).1
    if b then (multiply v z square).1 else square

theorem powers_exact (v z : Row (n+1)) (w : List Bool) :
    decode v (powers v z w) = (decode v z)^exponent w := by
  induction w with
  | nil => simp [powers,decode,one_word,exponent]
  | cons b w ih =>
    cases b <;> simp only [powers,exponent,Bool.false_eq_true,ite_false,ite_true,(multiply_exact ..).1,ih,
      zero_add,two_mul,pow_add,pow_one]

/-- The mask is evaluated on the actual bounded residue for the witness index. -/
def filterBit (v : Row (n+1)) (r : Raw (n+1)) (w : List Bool) : ZMod 2 :=
  form (coeffRow r.2) (entry (powers v (coeffRow r.1) w.reverse))

noncomputable def functional (v : Row (n+1)) (mask : Bits (n+1)) : Module.Dual (ZMod 2) (K v) :=
  (form (coeffRow mask)).comp (chart v).symm.toLinearMap

theorem filter_exact (v : Row (n+1)) (r : Raw (n+1)) (w : List Bool) :
    filterBit v r w = functional v r.2 ((decode v (coeffRow r.1))^exponent w.reverse) := by
  rw [← powers_exact, ← chart_word]
  simp only [filterBit,functional,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

noncomputable def pointEquiv (v : Row (n+1)) : Bits (n+1) ≃ K v :=
  (Equiv.arrowCongr (Equiv.refl _) bitEquiv.symm).trans (chart v).toEquiv

theorem point_value (v : Row (n+1)) (u : Bits (n+1)) : pointEquiv v u = decode v (coeffRow u) :=
  chart_packed v _

noncomputable def maskEquiv (v : Row (n+1)) : Bits (n+1) ≃ Module.Dual (ZMod 2) (K v) where
  toFun := functional v
  invFun := fun f i => bitEquiv (coeff (f.comp (chart v).toLinearMap) i)
  left_inv u := by
    funext i
    simp only [coeff,LinearMap.comp_apply,functional,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      unit_value,coeffRow,entry_packed,Equiv.apply_symm_apply]
  right_inv f := by
    let g := f.comp (chart v).toLinearMap
    have equal : coeffRow (fun i => bitEquiv (coeff g i)) = packed (coeff g) := by
      simp only [coeffRow,Equiv.symm_apply_apply]
    apply LinearMap.ext; intro x
    change form (coeffRow (fun i => bitEquiv (coeff g i))) ((chart v).symm x) = f x
    rw [equal,all_forms]; exact congrArg f ((chart v).apply_symm_apply x)

noncomputable def sampleEquiv (v : Row (n+1)) [Fact (Irreducible (divisor v))] :
    Raw (n+1) ≃ Sample (K v) := (pointEquiv v).prodCongr (maskEquiv v)

noncomputable def fieldFintype (v : Row (n+1)) : Fintype (K v) := Fintype.ofEquiv _ (pointEquiv v)

theorem field_card (v : Row (n+1)) [Fintype (K v)] : Fintype.card (K v)=2^(n+1) := by
  rw [← Fintype.card_congr (pointEquiv v)]; simp [Bits]

noncomputable def parity {N : ℕ} (v : Row (n+1)) (S : Finset (Fin N)) (r : Raw (n+1)) : ZMod 2 :=
  count_ S (fun i => functional v r.2 (decode v (coeffRow r.1)^i.val))

theorem parity_value {N : ℕ} (v : Row (n+1)) [Fact (Irreducible (divisor v))]
    (S : Finset (Fin N)) (r : Raw (n+1)) : parity v S r = answer S (sampleEquiv v r) := by
  change _ = (count_ S (fun i => functional v r.2 ((pointEquiv v r.1)^i.val)) : ZMod 2)
  rw [point_value]; rfl

/-- The four-bit comparison retains the full fourth-power bound, including
its slack for the independent probability of not finding any field. -/
theorem fourth_power {N : ℕ} {L : Type} [Field L] [Fintype L] [Algebra (ZMod 2) L]
    (S : Finset (Fin N)) (present : S.Nonempty) (size : 2*N≤Fintype.card L) :
    256*Fintype.card {f : Fin 4 → Sample L // fails S f} < 81*Fintype.card (Fin 4 → Sample L) := by
  classical
  rw [all_miss, Fintype.card_fun, Fintype.card_fin]
  let Y := (yes (K:=L) S).card
  let B := (no (K:=L) S).card
  let T := Fintype.card (Sample L)
  have partition : Y+B=T := Finset.card_add_card_compl _
  have good : T<4*Y := by
    rw [show T=Fintype.card L*Fintype.card (GlobalParityDualSampling.Dual L) from Fintype.card_prod ..,
      show Y=(yes (K:=L) S).card from rfl,yes_count]
    exact GlobalParityDualSampling.detect present size
  have bound : 4*B<3*T := by omega
  have pow_ := Nat.pow_lt_pow_left bound (by decide : (4:ℕ)≠0)
  rw [mul_pow,mul_pow] at pow_
  exact pow_

set_option maxHeartbeats 1000000 in
theorem raw_four {N : ℕ} (v : Row (n+1)) [Fact (Irreducible (divisor v))]
    (S : Finset (Fin N)) (present : S.Nonempty) (size : 2*N≤2^(n+1)) :
    256*Fintype.card {r : Fin 4 → Raw (n+1) // ∀ i, parity v S (r i)=0} <
      81*Fintype.card (Fin 4 → Raw (n+1)) := by
  classical
  letI := fieldFintype v
  let e := Equiv.arrowCongr (Equiv.refl (Fin 4)) (sampleEquiv v)
  let sub : {r : Fin 4 → Raw (n+1) // ∀i,parity v S (r i)=0} ≃
      {f : Fin 4 → Sample (K v) // fails S f} :=
    { toFun := fun r => ⟨fun i => sampleEquiv v (r.1 i),fun i => (parity_value v S (r.1 i)).symm.trans (r.2 i)⟩
      invFun := fun f => ⟨fun i => (sampleEquiv v).symm (f.1 i),fun i => by
        rw [parity_value,Equiv.apply_symm_apply]; exact f.2 i⟩
      left_inv := fun r => Subtype.ext (funext (fun i => (sampleEquiv v).symm_apply_apply (r.1 i)))
      right_inv := fun f => Subtype.ext (funext (fun i => (sampleEquiv v).apply_symm_apply (f.1 i))) }
  have room : 2*N ≤ Fintype.card (K v) := by rw [field_card]; exact size
  calc
    _ = 256*Fintype.card {f : Fin 4 → Sample (K v) // fails S f} := congrArg (256*·) (Fintype.card_congr sub)
    _ < 81*Fintype.card (Fin 4 → Sample (K v)) := fourth_power S present room
    _ = _ := congrArg (81*·) (Fintype.card_congr e).symm

#print axioms filter_exact
#print axioms raw_four
end Paper7.GlobalParityModulusSamples
