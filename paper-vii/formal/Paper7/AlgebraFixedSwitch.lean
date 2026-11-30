import Paper7.AlgebraSwitchRing
import Paper7.AlgebraPhysicalPinShape

/-! An arbitrary separately selected physical representative at every
arc of the fixed three-occurrence CNF gives the exact four-switch
restriction on the loopless original graph. -/

namespace Paper7.HCSwitch
open HCPermissions HamiltonianWitness PermanentEncoding OrdinaryPermissions MatchingPermutation
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {N k K:ℕ}

theorem fixed_restriction (rep:Edge (loopless N)→Fin K) (root:Fin N) (hN:2≤N)
    (fit:4*k≤N) (σ:Equiv.Perm (Fin N)) (pick:Fin k→Bool→Fin 3) (sign:Fin k→Bool→Bool) :
    Fintype.card (model (immutable (loopless N) root (bits (fun _=>true)
      (fun e j=>if j=rep e then decide (enabled (ring fit σ) pick sign e.val.1 e.val.2) else true))))=
        ∏b,((sign b false).toNat+(sign b true).toNat) := by
  let S:=ring fit σ
  let P:=enabled S pick sign
  let legal:=filtered (loopless N) P (fun _ _ h=>edge_loopless S (avoids_self hN σ) h.1)
  apply (full_cube (loopless N) root rep (fun e=>decide (P e.val.1 e.val.2))).trans
  rw [Fintype.card_congr (legal.trans (pathChoices S pick sign).symm),Fintype.card_pi]
  exact Finset.prod_congr rfl fun _ _=>local_choices _

#print axioms fixed_restriction
end Paper7.HCSwitch
