import Paper7.NativeDfsRootDirectFile
import Paper7.NativeDfsParameterTuple
import Paper7.NativeDfsExtensionLeafProduct
import Paper7.AlgebraPermissionIndexedFile

/-! Exact original (not packetized) graph query and a real physical
assembly rule; synthesis of the supplied components is a separate claim. -/
namespace Paper7.DiagonalCompose.GeometryRootABI
open DefinitionalCNF
open NativeDfsActive NativeDfsActive.Direct NativeDfsControl.Files
open NativeDfsExtension.Leaf.Product

theorem source_exact (h : Problem) :
    h.source =
      pair (tuple (![(h.g.E),h.g.V,h.g.H,h.g.s,h.g.delta,h.g.p,h.g.ell] : Fin 7 → Nat))
        (pair (NativeGraphTrial.rawEdges h.g.x h.g.y h.g.Y h.g.X) h.g.descriptor) := rfl

theorem source_size (h : Problem) :
    h.source.length =
      2*(tuple h.g.fields).length +
        (2*(h.g.E*(h.g.V.size+h.g.H.size+2))+h.g.descriptor.length+1)+1 := by
  change (pair (tuple h.g.fields) (pair (NativeGraphTrial.rawEdges h.g.x h.g.y h.g.Y h.g.X) h.g.descriptor)).length = _
  rw [pair_size, pair_size, NativeGraphTrial.raw_size]

theorem source_nontrivial (h : Problem) : 2 ≤ h.source.length := by
  rw [source_size]
  omega

/-- Counterexample to unconditional identity of the signed-raw and native
query ABIs. This is about bytes, not about nonexistence of a compiler. -/
theorem empty_not_native (h : Problem) :
    PermissionIndexedFile.write ([] : CNF (Fin 0)) ≠ h.source := by
  intro same
  have small : (PermissionIndexedFile.write ([] : CNF (Fin 0))).length = 1 := by
    rw [PermissionIndexedFile.length]
    change 3 * Nat.clog 2 1 + 1 + 0 + 0 * (Nat.clog 2 1 + 2) = 1
    rw [Nat.clog_one_right]
  have large := source_nontrivial h
  rw [same] at small
  omega

/-- Existing machine combinators really compose nine printers (seven
measured unary fields and two payload printers) from the same bytes.
No precomputed backend frame is supplied at run time. -/
theorem assemble {A : Type u} (raw : A → Word) (h : A → Problem)
    (numeric : ∀ j : Fin 7, Prints raw (fun i => tally ((h i).g.fields j)))
    (incidence : Prints raw (fun i => NativeGraphTrial.rawEdges (h i).g.x (h i).g.y (h i).g.Y (h i).g.X))
    (descriptor : Prints raw (fun i => (h i).g.descriptor)) :
    Prints raw (fun i => (h i).source) := by
  have fields := tuple_written raw (fun i => (h i).g.fields) numeric
  exact (fields.both (incidence.both descriptor))

theorem assemble_joint {A : Type u} (raw : A → Word) (h : A → Problem) (head : A → Word)
    (numeric : ∀ j : Fin 7, Prints raw (fun i => tally ((h i).g.fields j)))
    (incidence : Prints raw (fun i => NativeGraphTrial.rawEdges (h i).g.x (h i).g.y (h i).g.Y (h i).g.X))
    (descriptor : Prints raw (fun i => (h i).g.descriptor))
    (reader : Prints raw head) :
    Prints raw (fun i => pair (h i).source (head i)) :=
  (assemble raw h numeric incidence descriptor).both reader

/-- Necessary and sufficient physical producer interfaces for this exact
ABI, by the same frozen pair readers and tuple field readers. -/
theorem assemble_iff {A : Type u} (raw : A → Word) (h : A → Problem) :
    Prints raw (fun i => (h i).source) ↔
      (∀ j : Fin 7, Prints raw (fun i => tally ((h i).g.fields j))) ∧
      Prints raw (fun i => NativeGraphTrial.rawEdges (h i).g.x (h i).g.y (h i).g.Y (h i).g.X) ∧
      Prints raw (fun i => (h i).g.descriptor) := by
  constructor
  · intro emit
    change Prints raw (fun i =>
      pair (tuple ((h i).g.fields))
        (pair (NativeGraphTrial.rawEdges (h i).g.x (h i).g.y (h i).g.Y (h i).g.X) (h i).g.descriptor)) at emit
    exact ⟨fun j => emit.first.then_ (tuple_field (fun i => (h i).g.fields) j),
      emit.second.first, emit.second.second⟩
  · rintro ⟨fields, incidence, descriptor⟩
    exact assemble raw h fields incidence descriptor

#print axioms source_exact
#print axioms source_size
#print axioms source_nontrivial
#print axioms empty_not_native
#print axioms assemble
#print axioms assemble_joint
#print axioms assemble_iff
end Paper7.DiagonalCompose.GeometryRootABI
