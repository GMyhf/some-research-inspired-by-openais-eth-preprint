import HistogramFastHeaderCore
import Paper7.NativePublicNumberFiles
import Paper7.NativeValueChoiceGrid

/-! Prepare the low-precision, long-jet histogram root using the same physically
printed signed incidence file. E denotes the actual compact edge count. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace Paper7.DiagonalCompose.HistogramFastHeader
open NativeDfsActive NativeDfsActive.Direct NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open ChronologyFastHeader

attribute [local irreducible] Prints

theorem positive (h : Problem) : 0<jets h := by
  unfold jets radix
  positivity

theorem nativeBounds (h : Problem) (a : Entry h) :
    History.RootBounds (native h a).g 1 :=
  withScaleBounds (table h a) (max 1 h.g.E) le_rfl (by change 0<h.g.E+2; omega) (positive h)

theorem nativeCap (h : Problem) (a : Entry h) :
    (native h a).g.p ≤ 2*((native h a).g.s+1) := by
  change h.g.E+2 ≤ 2*(max 1 h.g.E+1)
  omega

theorem radixPrinted {α : Type} (src : α → Word) (G : α → Problem)
    (E : Prints src (fun a => tally (G a).g.E)) :
    Prints src (fun a => tally (radix (G a))) := by
  have H := NativePublicNumbers.quotient_from src (fun a => (G a).g.E)
    (fun _ => 2) (fun _ => (by decide : 0 < 2)) E (constant _ (tally 2))
  exact H.successor.successor

theorem jetsPrinted {α : Type} (src : α → Word) (G : α → Problem)
    (E : Prints src (fun a => tally (G a).g.E)) :
    Prints src (fun a => tally (jets (G a))) := by
  have B := radixPrinted src G E
  have BB := NativeValueOracle.ChoiceGrid.multiply B B
  apply (NativeValueOracle.ChoiceGrid.multiply BB BB).congr
  intro a
  apply congrArg tally
  unfold jets
  ring

theorem scalePrinted {α : Type} (src : α → Word) (G : α → Problem)
    (E : Prints src (fun a => tally (G a).g.E)) :
    Prints src (fun a => tally (max 1 (G a).g.E)) := by
  apply (E.ifEmpty (constant _ (tally 1)) E).congr
  intro a
  simp only [tally, List.length_replicate]
  by_cases zero : (G a).g.E = 0
  · simp [zero]
  · have pos : 1 ≤ (G a).g.E := Nat.pos_of_ne_zero zero
    simp [zero, max_eq_right pos]

private theorem seven {α : Type} (src : α → Word) (u0 u1 u2 u3 u4 u5 u6 : α → Nat)
    (t0 : Prints src (fun x => tally (u0 x))) (t1 : Prints src (fun x => tally (u1 x))) (t2 : Prints src (fun x => tally (u2 x))) (t3 : Prints src (fun x => tally (u3 x))) (t4 : Prints src (fun x => tally (u4 x))) (t5 : Prints src (fun x => tally (u5 x))) (t6 : Prints src (fun x => tally (u6 x))) :
    ∀ j : Fin 7, Prints src (fun x => tally ((![u0 x,u1 x,u2 x,u3 x,u4 x,u5 x,u6 x] : Fin 7 → Nat) j)) := by
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6

/-- Actual field counts from the physical source; the arbitrary semantic entry
family is not a precomputed input to the printer. -/
theorem tablePrinted {α : Type} (src : α → Word) (G : α → Problem)
    (A : ∀ i, Entry (G i)) (emit : Prints src (fun a => (G a).source)) :
    Prints src (fun i => (table (G i) (A i)).source) := by
  have fields (j : Fin 7) : Prints src (fun a => tally ((G a).g.fields j)) :=
    emit.then_ ((OriginalGraph.field j).reindex (fun a => (G a).g))
  have E : Prints src (fun a => tally (G a).g.E) := fields 0
  have f (j : Fin 7) : Prints src (fun a => tally ((table (G a) (A a)).g.fields j)) :=
    seven src (fun a => (G a).g.E) (fun a => (G a).g.V) (fun a => (G a).g.H)
      (fun a => (G a).g.s) (fun a => (G a).g.delta) (fun a => (G a).g.E+2)
      (fun a => jets (G a)) E (fields 1) (fields 2) (fields 3) (fields 4)
      E.successor.successor (jetsPrinted src G E) j
  have payload : Prints src (fun a => Files.pair (G a).g.graph.raw (G a).g.descriptor) :=
    emit.then_ ((copy Problem.source).second.reindex G)
  exact (tuple_written _ _ f).both payload

theorem nativePrinted {α : Type} (src : α → Word) (G : α → Problem)
    (A : ∀ i, Entry (G i)) (emit : Prints src (fun a => (G a).source)) :
    Prints src (fun i => (native (G i) (A i)).source) := by
  have E : Prints src (fun a => tally (G a).g.E) :=
    emit.then_ ((OriginalGraph.field 0).reindex (fun a => (G a).g))
  exact withScalePrinted src (fun i => table (G i) (A i)) (fun i => max 1 (G i).g.E)
    (tablePrinted src G A emit) (scalePrinted src G E)

theorem fromSigned (p H dt : Nat) (full : Bool)
    (A : ∀ q, Entry (ChronologicalConcrete.exactProblem p H dt full q)) :
    Prints signedBytes (fun q => (native (ChronologicalConcrete.exactProblem p H dt full q) (A q)).source) :=
  nativePrinted signedBytes _ A (ChronologicalConcrete.original_query p H dt full)

#print axioms nativeCap
#print axioms nativeBounds
#print axioms radixPrinted
#print axioms jetsPrinted
#print axioms nativePrinted
#print axioms fromSigned
end Paper7.DiagonalCompose.HistogramFastHeader
