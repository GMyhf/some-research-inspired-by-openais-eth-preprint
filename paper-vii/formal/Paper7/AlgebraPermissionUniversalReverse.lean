import Paper7.AlgebraPermissionUniversalVerifierQuery
import Paper7.AlgebraPermissionUniversalInstance

/-! A single explicit ordinary 3-CNF query on binary witnesses yields
the same full word used by the original forward reduction. The query
uses four public p-bit tables at each original literal occurrence, with
a parsimonious extension for every Boolean gate. -/
namespace Paper7.PermissionUniversalReverse
open DefinitionalCNF CNFCloning PermissionUniversalVerifier PermissionUniversalVerifierQuery SharedCircuit
  PermissionUniversalInstance PermissionUniversalSoft PermissionUniversalRight
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)

noncomputable abbrev work (p h dt:ℕ):=width F p h dt
noncomputable abbrev free (p h dt:ℕ):=PermissionUniversalWord.power (rows F) (label F) (assign F) (work F p h dt)
noncomputable abbrev Inputs (p h dt:ℕ):=Bits (rows F) (work F p h dt) (free F p h dt)

omit [DecidableEq V] in
theorem bits (p h dt:ℕ):Fintype.card (Inputs F p h dt)=Fintype.card (Clone F)+edges F+
    edges F*work F p h dt+free F p h dt:=by simp [edges,Fintype.card_prod];omega

omit [DecidableEq V] in
theorem original (n p h dt:ℕ) (three:∀C∈F,C.length≤3):
    ∃s:ℕ,∃P:Program (BoolGate (Inputs F p h dt)) s,∃o:Fin s,
      s≤18*(rows F).length+edges F*(92*work F p h dt+36)+4 ∧
      (withOutput P o).length≤3*s+1 ∧ (∀C∈withOutput P o,C.length≤3) ∧
      ((Nat.card {v:Inputs F p h dt⊕Fin s→Bool // Holds (withOutput P o) v}:ℕ):FinitePrecision.Word (work F p h dt))=
        scalar F n p h dt:=by
  obtain ⟨s,P,o,gates,cls,w,eq⟩:=ordinary (rows F) (edge (coeff (offset F+2))) (work F p h dt) (free F p h dt)
    (encode_width F three)
  exact ⟨s,P,o,gates,cls,w,eq.trans (PermissionUniversalWord.nominal (rows F) (label F) (assign F) n).symm⟩

#print axioms bits
#print axioms original
end Paper7.PermissionUniversalReverse
