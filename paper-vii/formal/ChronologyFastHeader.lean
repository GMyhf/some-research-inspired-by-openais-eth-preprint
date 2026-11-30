import ChronologicalActualDispatch
import Paper7.NativeDfsOriginalIncidences

/-! Preserve the actual chronological graph and signed input when preparing the
recursive (rather than the enumeration) header. No rate estimate is inferred
from either changing the schedule or printing a file. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace Paper7.DiagonalCompose.ChronologyFastHeader
open DefinitionalCNF PermissionDiagonalOrder
open NativeDfsActive NativeDfsActive.Direct NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.CircuitBlocks.Boundary.Monomial

/-- The order and the type of the edges, and every native data field other
than the two displayed schedule fields, are definitionally unchanged. -/
def withSchedule (h : Problem) (s δ : Nat) : Problem :=
  ⟨{h.g with s := s, delta := δ}, h.entry⟩

def forHistory (h : Problem) : Problem :=
  withSchedule h h.g.E (History.maximum h.g)

theorem incidences (h : Problem) (s δ : Nat) :
    (withSchedule h s δ).g.x = h.g.x ∧ (withSchedule h s δ).g.y = h.g.y ∧
    (withSchedule h s δ).g.Y = h.g.Y ∧ (withSchedule h s δ).g.X = h.g.X ∧
    (withSchedule h s δ).g.graph.raw = h.g.graph.raw ∧
    (withSchedule h s δ).g.descriptor = h.g.descriptor := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem requests (h : Problem) (s δ : Nat) (σ : Fin h.g.E → Bool)
    (i : Fin (h.g.V+h.g.H)) (bits : List Bool) :
    (NativeDfsLeaf.OwnerFile.Query.mk (withSchedule h s δ).geom σ i).ports =
      (NativeDfsLeaf.OwnerFile.Query.mk h.geom σ i).ports ∧
    (withSchedule h s δ).ask i bits = h.ask i bits ∧
    (withSchedule h s δ).entry i bits = h.entry i bits := ⟨rfl,rfl,rfl⟩

theorem valid_iff (h : Problem) (s δ : Nat) (D : Decider) (o : Fin D.k) (T W : Nat) :
    (withSchedule h s δ).valid D o T W ↔ h.valid D o T W := Iff.rfl

theorem leafClock (p H dt : Nat) (full : Bool) :
    ∃D : Decider, ∃o : Fin D.k, ∃C e : Nat, ∀q s δ,
      let h := withSchedule (ChronologicalConcrete.exactProblem p H dt full q) s δ
      let T := C*(Dispatch.peakRequest h+1)^e
      h.valid D o T T := by
  obtain ⟨D,o,C,e,ok⟩ := ChronologicalConcrete.actual_leaf p H dt full
  refine ⟨D,o,C,e,?_⟩
  intro q s δ
  let h := ChronologicalConcrete.exactProblem p H dt full q
  let T := C*(Dispatch.peakRequest h+1)^e
  have previous : h.valid D o T T := ok q
  apply (valid_iff h s δ D o T T).mpr previous

def numbers (h : Problem) : Fin 5 → Nat := ![h.g.E,h.g.V,h.g.H,h.g.p,h.g.ell]
def bare (h : Problem) : Word :=
  Files.pair (tuple (numbers h)) (Files.pair h.g.graph.raw h.g.descriptor)

private theorem origField (j : Fin 7) :
    Prints Problem.source (fun h => tally (h.g.fields j)) :=
  (OriginalGraph.field j).reindex Problem.g

/-- Repack the actual measured/printed seven-field chronological source as the
five-field input of Raw.complete. s, delta are not supplied by the caller. -/
theorem barePrinter : Prints Problem.source bare := by
  have f (i : Fin 5) : Prints Problem.source (fun h => tally (numbers h i)) := by
    fin_cases i
    · exact origField 0
    · exact origField 1
    · exact origField 2
    · exact origField 5
    · exact origField 6
  exact (tuple_written _ _ f).both (copy Problem.source).second

theorem bareFromSigned (p H dt : Nat) (full : Bool) :
    Prints signedBytes (fun q => bare (ChronologicalConcrete.exactProblem p H dt full q)) :=
  (ChronologicalConcrete.original_query p H dt full).then_
    (barePrinter.reindex (ChronologicalConcrete.exactProblem p H dt full))

def actualInput (h : Problem) (edges : 0<h.g.E) : History.Raw.Input :=
  ⟨forHistory h,edges,rfl,rfl⟩

theorem bare_exact (h : Problem) (edges : 0<h.g.E) :
    (actualInput h edges).source = bare h := rfl

/-- Actual Raw.complete, reached from signed formula bytes only; use its degree
scanner, not external advice containing a maximum-degree certificate. -/
theorem completeFromSigned (p H dt : Nat) (full : Bool) :
    Prints (fun q : {q : Paper7.DiagonalCompose.MeasuredEdges.SignedThree // 0<(ChronologicalConcrete.exactProblem p H dt full q).g.E} =>
      signedBytes q.1) (fun q => (forHistory (ChronologicalConcrete.exactProblem p H dt full q.1)).source) := by
  let G := ChronologicalConcrete.exactProblem p H dt full
  let A := {q : Paper7.DiagonalCompose.MeasuredEdges.SignedThree // 0<(G q).g.E}
  let I : A → History.Raw.Input := fun q => actualInput (G q.1) q.2
  have pre : Prints (fun q : A => signedBytes q.1) (fun q => (I q).source) :=
    (bareFromSigned p H dt full).reindex (fun q : A => q.1)
  exact pre.then_ (History.Raw.complete.reindex I)

theorem bounds (h : Problem) (he : 0<h.g.E) (hp : 0<h.g.p) (hℓ : 0<h.g.ell) :
    History.RootBounds (forHistory h).g 1 :=
  History.original_bounds _ he rfl rfl hp hℓ

/-- A total, actual maximum-degree printer. As in the original normalized physical
ABI, its value is one at an empty graph. This version supports arbitrary
separately measured scales and has no exception at zero edges. -/
def positiveDegree (h : Problem) : Nat := SourceGraph.degree h.g.graph

theorem degreePrinted : Prints Problem.source (fun h => tally (positiveDegree h)) := by
  have naked : Prints Problem.source (fun h => SourceGraph.naked h.g.graph) := by
    apply Files.frame Problem.source (by decide : 4≤252)
      (fun h => NativeGraphMeasure.values h.g.E h.g.V h.g.H 0) (fun h => h.g.graph.raw)
    · intro i
      fin_cases i
      · exact origField 0
      · exact origField 1
      · exact origField 2
      · exact constant _ []
    · exact (copy Problem.source).second.first
  exact naked.then_ (SourceGraph.degree_file.reindex (fun h : Problem => h.g.graph))

theorem withScalePrinted {α : Type u} (src : α → Word) (G : α → Problem)
    (s : α → Nat) (emit : Prints src (fun a => (G a).source))
    (scale : Prints src (fun a => tally (s a))) :
    Prints src (fun a => (withSchedule (G a) (s a) (positiveDegree (G a))).source) := by
  let J := fun a => withSchedule (G a) (s a) (positiveDegree (G a))
  have f (i : Fin 7) : Prints src (fun a => tally ((J a).g.fields i)) := by
    fin_cases i
    · exact emit.then_ ((origField 0).reindex G)
    · exact emit.then_ ((origField 1).reindex G)
    · exact emit.then_ ((origField 2).reindex G)
    · exact scale
    · exact emit.then_ (degreePrinted.reindex G)
    · exact emit.then_ ((origField 5).reindex G)
    · exact emit.then_ ((origField 6).reindex G)
  have payload : Prints src (fun a => Files.pair (G a).g.graph.raw (G a).g.descriptor) :=
    emit.then_ ((copy Problem.source).second.reindex G)
  exact (tuple_written _ _ f).both payload

/-- Full source root invariant (not the precision/rate cap) for any positive
printed scale containing the same exact edge list, including the empty case. -/
theorem withScaleBounds (h : Problem) (s : Nat) (hs : max 1 h.g.E ≤ s)
    (hp : 0<h.g.p) (hℓ : 0<h.g.ell) :
    History.RootBounds (withSchedule h s (positiveDegree h)).g 1 := by
  have room := SourceGraph.room h.g.graph
  have hd : positiveDegree h ≤ NativePhysicalSlots.Packing.degree s (positiveDegree h) :=
    Nat.le_max_left ..
  refine ⟨room.1,room.2.trans hs,hp,hℓ,?_,?_,?_⟩
  · change h.g.E≤1*s
    rw [Nat.one_mul]
    exact (Nat.le_max_right 1 h.g.E).trans hs
  · intro v
    rw [SourceGraph.fiber]
    exact (SourceGraph.extent h.g.x v).trans
      (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans hd)
  · intro v
    rw [SourceGraph.fiber]
    exact (SourceGraph.extent h.g.y v).trans
      (((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)).trans hd)

#print axioms requests
#print axioms valid_iff
#print axioms leafClock
#print axioms bareFromSigned
#print axioms completeFromSigned
#print axioms bounds
#print axioms withScalePrinted
#print axioms withScaleBounds
end Paper7.DiagonalCompose.ChronologyFastHeader
