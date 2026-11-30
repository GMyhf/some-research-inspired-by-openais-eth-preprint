import FrozenReferenceOrder
import VacantFrozenAlignment
import Paper7.NativeDfsRootFrame

namespace Paper7.DiagonalFrontend.FrozenReferenceOrder
open DefinitionalCNF CNFCloning NativeDfsActive FullCloneCertificate

/-- This is the exact port-word theorem still required for full frozen
correspondence. The equality must use the frozen cycle-row enumeration,
not a choice-free chronological enumeration. Neither the reference
certificate nor this theorem is assumed in the checked pure serializer. -/
def NativeRowsAgreement {n : ℕ} (F : CNF (Fin n)) (g : OriginalGraph) : Prop :=
  let raw := DirectoryRaw.forgetIndices F
  let rows := selectedRows n raw (reference F)
  g.E=2*rows.length ∧
    ∀ (i : Fin g.E), (CompactGraphRows.allRows (n+(NativeSeatCoordinates.oldRecords raw).length) rows)[i.val]? =
      some ((g.x i).val,(g.y i).val,g.Y i,g.X i)

end Paper7.DiagonalFrontend.FrozenReferenceOrder

namespace Paper7.DiagonalFrontend.FrozenReferenceOrder
open DefinitionalCNF CNFCloning NativeDfsActive NativeDfsNetwork
open FullCloneCertificate

private theorem pair_format (a b : List Bool) :
    QueryFrame.frame a b=NativeDfsControl.Files.pair a b := by
  simp [QueryFrame.frame,CircuitLanguages.Relativized.Counter.Tagged.pairWord,
    CircuitLanguages.Fields.unary,List.append_assoc]

private theorem tuple_format {k : ℕ} (xs : Fin k→ℕ) :
    CompactQuery.tuple (List.ofFn xs)=NativeDfsControl.Files.tuple xs := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [List.ofFn_succ,CompactQuery.tuple,pair_format,ih]
    rfl

/-- The exact field/row serialization theorem for a typed original graph.
Unlike a graph-isomorphism statement, the input rows have the same signs,
ordinals, and ordering, so the conclusion is literal bit equality.
`NativeRowsAgreement` identifies the remaining concrete enumeration
lemma needed to invoke this on the frozen reference circuit. -/
theorem original_source_format (g : OriginalGraph)
    (rows : List (ℕ×ℕ×Bool×Bool))
    (exactRows : rows=List.ofFn (fun i : Fin g.E =>
      ((g.x i).val,(g.y i).val,g.Y i,g.X i))) :
    CompactGraphRows.source (CompactQuery.tuple (List.ofFn g.fields))
      (VacantSeats.rowBlock g.V.size g.H.size rows) g.descriptor = g.source := by
  have fmt : VacantSeats.rowBlock g.V.size g.H.size rows=g.graph.raw := by
    rw [exactRows]
    let loc := NativeGraphTrial.endpoints g.x g.y
    change (List.ofFn (fun i : Fin g.E =>
      ((g.x i).val,(g.y i).val,g.Y i,g.X i))).flatMap
        (fun (l,r,Y,X)=>VacantSeats.rowBytes g.V.size g.H.size l r Y X) =
      (List.range g.E).flatMap (NativePhysicalSlots.File.edgeRow loc g.Y g.X)
    exact OrderedRowBytes.same_index _ _ _ (VacantAlignment.row_schema loc g.Y g.X)
  rw [CompactGraphRows.source,OriginalGraph.source,tuple_format,fmt,pair_format,pair_format]

#print axioms original_source_format
end Paper7.DiagonalFrontend.FrozenReferenceOrder

namespace Paper7.DiagonalFrontend.FrozenReferenceOrder
open NativeDfsActive

/-- Build the actual native OriginalGraph from the checked ordered row
list; g.x, g.y, g.Y and g.X now come from that list, not a pointwise
agreement hypothesis supplied by the caller. Bounded endpoint names
remain an explicit type-level obligation, not a byte-level assumption. -/
def ofOrderedRows (V H s delta p : ℕ) (descriptor : List Bool)
    (rows : List (ℕ×ℕ×Bool×Bool))
    (fits : ∀ i : Fin rows.length, rows[i].1 < V ∧ rows[i].2.1 < H) :
    OriginalGraph where
  E := rows.length
  V := V
  H := H
  x := fun i=>⟨rows[i].1,(fits i).1⟩
  y := fun i=>⟨rows[i].2.1,(fits i).2⟩
  Y := fun i=>rows[i].2.2.1
  X := fun i=>rows[i].2.2.2
  s := s
  delta := delta
  p := p
  ell := 1
  descriptor := descriptor

theorem constructed_source_exact (V H s delta p : ℕ) (descriptor : List Bool)
    (rows : List (ℕ×ℕ×Bool×Bool))
    (fits : ∀ i : Fin rows.length, rows[i].1 < V ∧ rows[i].2.1 < H) :
    let g := ofOrderedRows V H s delta p descriptor rows fits
    CompactGraphRows.source
      (CompactQuery.tuple [rows.length,V,H,s,delta,p,1])
      (VacantSeats.rowBlock V.size H.size rows) descriptor = g.source := by
  let g := ofOrderedRows V H s delta p descriptor rows fits
  have fields : List.ofFn g.fields=[rows.length,V,H,s,delta,p,1] := rfl
  rw [←fields]
  apply original_source_format g rows
  apply List.ext_getElem
  · simp [g,ofOrderedRows]
  · intro i hi hj
    rw [List.getElem_ofFn]
    change rows[i] = (rows[i].1,rows[i].2.1,rows[i].2.2.1,rows[i].2.2.2)
    rcases rows[i] with ⟨a,b,c,d⟩
    rfl

#print axioms constructed_source_exact
end Paper7.DiagonalFrontend.FrozenReferenceOrder
