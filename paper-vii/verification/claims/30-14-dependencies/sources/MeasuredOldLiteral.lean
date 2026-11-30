import MeasuredOriginalRows
import Paper7.GlobalLayoutCNFPorts

namespace Paper7.DiagonalCompose.MeasuredEdges
open NativeDfsActive.Direct NativeDfsControl.Files
open Paper7.DiagonalCompose.GeometryRootABI
open DefinitionalCNF PermissionDiagonalOrder CNFCloning
open GlobalLayout

structure SignedThree extends Signed where
  three : ∀ c ∈ cnf, c.length ≤ 3

def SignedThree.job (q : SignedThree) : CNFPorts.Form :=
  ⟨⟨q.n,q.cnf,q.three⟩,q.bounded⟩

def literalAt (q : SignedThree)
    (e : Position q.cnf) : CNFPorts.Lit :=
  ⟨⟨q.job,e.1⟩,e.2⟩

theorem byteABIs (q : SignedThree) (e : Position q.cnf) :
    CNFPorts.litFile (literalAt q e) =
      pair (pair q.toSigned.raw (tally e.1.val)) (tally e.2.val) := rfl

/-- Once an actual inverse locator emits the two source coordinates,
the numeric clause ID and original polarity use frozen physical
parsing, not a second supplied bit observer. -/
theorem observedOldLiteral {A : Type} (raw : A → Word) (q : A → SignedThree)
    (e : ∀ a,Position (q a).cnf)
    (lookup : Prints raw (fun a => pair (pair (q a).toSigned.raw (tally (e a).1.val))
      (tally (e a).2.val))) :
    Prints raw (fun a => tally (e a).1.val) ∧
    Prints raw (fun a => [(CNFPorts.lit (literalAt (q a) (e a))).value.2]) ∧
    Prints raw (fun a => tally (CNFPorts.rank_ (literalAt (q a) (e a)))) := by
  let select := fun a => literalAt (q a) (e a)
  have physical : Prints raw (CNFPorts.litFile ∘ select) :=
    lookup.congr (fun a => (byteABIs (q a) (e a)).symm)
  exact ⟨lookup.first.second, physical.then_ (CNFPorts.sign.reindex select),
    physical.then_ (CNFPorts.occurrence.reindex select)⟩

#print axioms byteABIs
#print axioms observedOldLiteral
end Paper7.DiagonalCompose.MeasuredEdges
