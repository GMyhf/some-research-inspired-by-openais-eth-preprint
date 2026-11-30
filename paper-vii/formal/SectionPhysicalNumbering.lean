import SectionPermittedChoice
import CanonicalPacketFullClock
namespace Paper7.CP131CarrierOrder.SectionQuantifier
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open scoped Classical
noncomputable section

/-- The physical numbering of §30.14 is provably the literal prefix-count
of a supplied core clause file. -/
theorem core_ordinal {V : Type} (A : CNF V) (p : Position A) :
    (numbering A p).val = total (A.take p.1.val)+p.2.val := by
  induction A with
  | nil => exact Fin.elim0 p.1
  | cons R A ih =>
    rcases p with ⟨i,k⟩
    refine Fin.cases (motive:=fun j => ∀a : Fin ((R::A)[j].length),
      (numbering (R::A) ⟨j,a⟩).val = total ((R::A).take j.val)+a.val)
      ?_ (fun j => ?_) i k
    · intro a
      change a.val=0+a.val
      exact (Nat.zero_add _).symm
    · intro a
      change R.length+(numbering A ⟨j,a⟩).val = (R.length+total (A.take j.val))+a.val
      rw [ih]
      exact (Nat.add_assoc _ _ _).symm

open Paper7.DiagonalCompose
open DiagonalCompose.MeasuredEdges DiagonalCompose.MeasuredEdges.ChronologyPhysical
open DiagonalCompose.ChronologicalConcrete DiagonalCompose.ChronologicalConcrete.Packet
open CircuitLanguages Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Direct

/-- Fixed ordinary composition for the actual chronological choice of the
§30.14 core and its decoder, from the same original ordinary raw file. The
word fed to the receiver is the actual child or complete probe of that core. -/
theorem prose_scope_count (rank p H dt : ℕ) (full : Bool) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ c a C e U u A b B d : ℕ, ∀ q : SignedThree,
      let h := exactProblem p H dt full q
      let P := A*((signedBytes q).length+1)^b
      let Q := B*((pair (signedBytes q) (headerFor q p H dt full).bytes).length
        +width q p H dt+1)^d
      let P₀ := U*((signedBytes q).length+1)^u
      let S := C*(h.source.length+1)^e
      let T := c*(Dispatch.peakRequest h+1)^a
      ∃ t ≤ P+1+Q+(P₀+1+(2^h.g.E+1)*(S+784*(h.g.V+h.g.H+1)*T)),
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (BitStream.low (q.n+1)
            (Fintype.card {x : Fin q.n → Bool // Holds q.cnf x}) []))
          t (max P (Q+max P₀ (S+256*T))) := by
  exact bare_packet_count_clock rank p H dt full

#print axioms core_ordinal
#print axioms prose_scope_count
end
end Paper7.CP131CarrierOrder.SectionQuantifier
