import NativeModeRightSourceValue
import NativeModeFibreReindex
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsActive NativeModeJetResponse
open NativeSourceCount (Incidence sourceFibre toSourceSupport)
open Menu (Wires)
open scoped BigOperators

def leftGroupJet (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    Jet a.p (a.d+1) :=
  retypeJet (left_dims a g (encodedRoot a.m w)).1
    (left_dims a g (encodedRoot a.m w)).2
    (leftValue (a.leftJob g (encodedRoot a.m w)))

def rightGroupJet (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    Jet a.p (a.d+1) :=
  retypeJet (right_dims a g (encodedRoot a.m w)).1
    (right_dims a g (encodedRoot a.m w)).2
    (rightValue (a.rightJob g (encodedRoot a.m w)))

theorem retypeJet_two_pow {p e q f : Nat} (hp : p=q) (he : e=f) (n : Nat) :
    retypeJet hp he ((2 : Jet p e)^n) = (2 : Jet q f)^n := by
  cases hp
  cases he
  rfl

theorem actual_right_group_jet (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    rightGroupJet a w g = (2 : Jet a.p (a.d+1)) ^
      ((rightSourceBucket (a.inp g)).varsBlock.set.card -
        ((rightOriginMask a w g).image
          (fun i => ((NativeDescriptorMonomials.rightGroupOrdered
            (rightSourceBucket (a.inp g))).get i).2)).card) := by
  unfold rightGroupJet
  rw [actual_right_source_value, retypeJet_two_pow]

theorem actual_split_group_product (a : Environment) (w : Choices a.m) :
    (∏ i : Fin (a.graph.V+a.graph.H),a.dataValue (encodedRoot a.m w) i) =
      (∏ g : Fin a.m.a.J,leftGroupJet a w g) *
      (∏ g : Fin a.m.a.J,rightGroupJet a w g) := by
  change (∏ i : Fin (a.m.a.J+a.m.a.J),a.dataValue (encodedRoot a.m w) i) = _
  simp only [Fin.prod_univ_add, Environment.dataValue, Fin.addCases_left, Fin.addCases_right,
    leftGroupJet, rightGroupJet]

/-- The two endpoint families can be checked independently. The native
physical contraction is then the source-fibre sum of their product; spare
codes are rejected by the actual callbacks before reindexing. -/
theorem actual_group_fibre_sum (a : Environment)
    (L R : Finset (Incidence a.m.a.q) → Fin a.m.a.J → Jet a.p (a.d+1))
    (l : ∀ w g, leftGroupJet a w g = L (toSourceSupport a.m w) g)
    (r : ∀ w g, rightGroupJet a w g = R (toSourceSupport a.m w) g) :
    (localJob a.graph a.localEval).original =
      ∑ S : sourceFibre a.m, (∏ g, L S.val g) * (∏ g, R S.val g) := by
  refine actual_native_reindex_fibre a (fun S => (∏ g, L S g) * (∏ g, R S g)) ?_
  intro w
  rw [actual_split_group_product]
  simp only [l w, r w]

#print axioms retypeJet_two_pow
#print axioms actual_right_group_jet
#print axioms actual_split_group_product
#print axioms actual_group_fibre_sum
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
