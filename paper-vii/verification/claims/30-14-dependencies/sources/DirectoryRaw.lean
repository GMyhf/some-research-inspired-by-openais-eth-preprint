import NativeSeatCoordinates
import Paper7.AlgebraPermissionIndexedFile

/-! First executable generator for the actual chronological reserved
packet directory from a bare clause file. This only constructs the
reserved subsection, not a physical TM clock or the complete query
including every vacant page and terminal probe selector. -/
namespace Paper7.DiagonalFrontend.DirectoryRaw
open DefinitionalCNF PermissionIndexedFile
open NativeSeatCoordinates

def forgetIndices {n : ℕ} (F : CNF (Fin n)) : List (List (Nat×Bool)) :=
  F.map (fun C=>C.map (fun (i,b)=>(i.val,b)))

def rawReserved (k : ℕ) (input : List Bool) :
    Option (List (LiteralRecord×Bool×Bool) × List Bool) := do
  let (pack,tail) ← PermissionIndexedFile.parse input
  return (reserved (forgetIndices pack.2) pack.1 k, tail)

theorem raw_exact {n : ℕ} (F : CNF (Fin n)) (k : ℕ) (tail : List Bool) :
    rawReserved k (PermissionIndexedFile.write F++tail)=
      some (reserved (forgetIndices F) n k,tail) := by
  rw [rawReserved,PermissionIndexedFile.read]
  rfl

#print axioms raw_exact
end Paper7.DiagonalFrontend.DirectoryRaw
