import T2ExactPrecisionReadout
import NativeModeChargedSourceFibre
import NativeModePackedExactFibre
import NativeModePackedOrderSeal

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeSourceCount
open NativeBucket.Width.Menu (Base Slot leftOwner rightOwner)
open scoped BigOperators Classical

def rectangularSlot (b : Base) (e : Incidence b.q) : Slot b :=
  (leftOwner b e.val.1, rightOwner b e.val.2)

def rectangularCutoff (b : Base) (d k : Nat) := k*(b.q.rows.length+2*d)

def rectangularWeight (b : Base) (d : Nat) (S : Finset (Incidence b.q)) :
    Jet (d+1) (d+1) :=
  MainDifferences.diff S (fun T => MvPolynomial.eval (MainDifferences.point T)
    (paritySystem (w:=d+1) (liftRow b.q) d)) *
    (2 : Jet (d+1) (d+1)) ^ (b.q.n - (S.image variableEnd).card)

/-- Exact integer represented by the physical rectangular counter's
coefficient accumulation, provided each visited word contributes its
source fibre. Rejected words contribute zero; all counter positions
occur once, including K=0. This is the readout law, not the loop cost. -/
theorem actual_rectangle_exact_count (b : Base) (d k : Nat) (retained : b.q.n ≤ d)
    (arity : ∀ i : Fin b.q.rows.length, ∀ t ∈ b.q.rows.get i, t.card ≤ k)
    (jet : Word (Slot b) (rectangularCutoff b d k) → Jet (d+1) (d+1)) :
    let K := rectangularCutoff b d k
    (∀ w : Word (Slot b) K,
      jet w =
        ∑ S ∈ (eligible K : Finset (Finset (Incidence b.q))).filter
          (fun T => codeOf (rectangularSlot b) K T = w), rectangularWeight b d S) →
    (∑ j : Fin (2^(digitWidth K*(b.J*b.J))),
      coeffSum (d+1) (d+1) (jet (sweptModeEquiv b.J K j))).val = sourceCount b.q := by
  intro K correct
  have sumeq : (∑ w, jet w) =
      ∑ S ∈ (eligible K : Finset (Finset (Incidence b.q))), rectangularWeight b d S := by
    calc
      _ = ∑ w : Word (Slot b) K,
        ∑ S ∈ (eligible K : Finset (Finset (Incidence b.q))).filter
          (fun T => codeOf (rectangularSlot b) K T = w), rectangularWeight b d S :=
        Finset.sum_congr rfl (fun w _ => correct w)
      _ = _ := sum_over_packed_modes (rectangularSlot b) K (rectangularWeight b d)
  have perm : (∑ j : Fin (2^(digitWidth K*(b.J*b.J))),
      coeffSum (d+1) (d+1) (jet (sweptModeEquiv b.J K j))) =
      ∑ w : Word (Slot b) K, coeffSum (d+1) (d+1) (jet w) := by
    apply Fintype.sum_equiv (sweptModeEquiv b.J K)
    intro _
    rfl
  rw [perm]
  change ((∑ w, coeffSumAdd (d+1) (d+1) (jet w))).val = sourceCount b.q
  rw [←map_sum,sumeq]
  have H : Fintype.card (Fin b.q.n) ≤ d := by simpa only [Fintype.card_fin] using retained
  have hc := compact_parity_count (w:=d+1) (liftRow b.q) variableEnd d k H le_rfl
    (lifted_scopes b.q k arity)
  dsimp only at hc
  rw [reduceCoeff_self,RingHom.id_apply,true_source_value] at hc
  simpa only [eligible,rectangularWeight,K,rectangularCutoff,Fintype.card_fin,
    coeffSumAdd,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using hc

#print axioms actual_rectangle_exact_count
end SharpETH.Compact.ModeTraversal
