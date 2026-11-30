import ChronologicalActualDispatch
import ChronologicalPublicSchedule
import ChronologicalModelEquiv
import ScheduleClock

/-! The sender, native leaf evaluator, counted Direct backend and Lucas
decoder are real ordinary-machine components. Separate residual theorems
must still discharge exact OrderedRows and the actual fiber-cycle law. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Direct
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open CircuitLanguages Preparation ReductionLanguages
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open scoped Classical
attribute [local instance] Classical.propDecidable

def receiverHeader (j : CP131.DiagonalRaw.Header) : Header :=
  ⟨j.width,j.d,j.twos,j.threes,j.fives,0,j.oldOccurrences,j.declared⟩

theorem frozen_header (q : SignedThree) (p H dt : Nat) (full : Bool) :
    diagonalHeader q.cnf p H dt full=receiverHeader (CP131.DiagonalRaw.actual q.cnf p H dt full) := by
  let atN (n : Nat) : Header :=
    let G := encode q.cnf
    let j := n+1
    let w := PermissionDiagonalSource.sourceWidth G j p H dt
    ⟨w,n+2,PermissionDiagonalOriginal.k₀ G j,
      (if full then PermissionDiagonalProbe.exterior G j w+PermissionDiagonalOriginal.b₃ G j w
      else PermissionDiagonalOriginal.b₃ G j w),PermissionDiagonalOriginal.b₅ G j,0,
      PermissionUniversalAugmentedSize.old G,n⟩
  change atN (Fintype.card (Fin q.n))=atN q.n
  rw [Fintype.card_fin]

theorem header_eq_own (q : SignedThree) (p H dt : Nat) (full : Bool) :
    diagonalHeader q.cnf p H dt full =
      ChronologicalCount.header (concrete q) q.n (exactProblem p H dt full q).g.p full := by
  have eq := same_public_header q p H dt full
  have target := congrArg receiverHeader eq
  have width := congrArg CP131.DiagonalRaw.Header.width eq
  change (exactProblem p H dt full q).g.p=
    PermissionDiagonalSource.sourceWidth (concrete q) (q.n+1) p H dt at width
  rw [frozen_header q p H dt full, target, width]
  rfl

theorem actual_handoff (p H dt : Nat) (full : Bool) :
    Prints signedBytes (fun q=>pair (exactProblem p H dt full q).source
      (ChronologicalCount.header (concrete q) q.n (exactProblem p H dt full q).g.p full).bytes) := by
  have hdr := ((ScheduleClock.header_from_source p H dt full).reindex publicSourceJob).congr
    (fun q=>congrArg Header.bytes (header_eq_own q p H dt full))
  exact (original_query p H dt full).both hdr

def normalCount (q : SignedThree) : Nat :=
  Fintype.card {x : Fin q.n→Bool // Holds q.cnf x}

theorem count_bound (q : SignedThree) : normalCount q≤2^q.n := by
  simpa only [normalCount,Fintype.card_fin] using PermissionUniversalFormula.limit q.cnf

theorem one_actual_run (p H dt : Nat) (full : Bool)
    (cycles : ∀q,FiberCycles q)
    (rowLaw : ∀q,OrderedRows (exactProblem p H dt full q)
      (compactWordNet (concrete q) (q.n+1) (exactProblem p H dt full q).g.p full)) :
    ∃Z : Decider, ∃o : Fin Z.k, ∃c a C e U u B b : Nat, ∀q,
      let h := exactProblem p H dt full q
      let hdr := ChronologicalCount.header (concrete q) q.n h.g.p full
      let P := U*((signedBytes q).length+1)^u
      let Q := B*((pair h.source hdr.bytes).length+h.g.p+1)^b
      let S := C*(h.source.length+1)^e
      let T := c*(Dispatch.peakRequest h+1)^a
      ∃t≤P+1+Q+(2^h.g.E+1)*(S+784*(h.g.V+h.g.H+1)*T),
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (BitStream.low (q.n+1) (normalCount q) [])) t (max P (Q+(S+256*T))) := by
  obtain ⟨M,m,c,a,valid⟩:=actual_leaf p H dt full
  let h := exactProblem p H dt full
  let time := fun q=>c*(Dispatch.peakRequest (h q)+1)^a
  obtain ⟨Z,o,C,e,U,u,B,b,proof⟩ := ChronologicalCount.counted_own_machine h Carrier concrete
    (fun q=>q.n) normalCount time time full signedBytes M m (actual_handoff p H dt full)
    valid (fun _=>rfl) rowLaw every_copy_used
    (fun q=>exact_model_count q (cycles q)) count_bound (fun q=>real_chronological_precision q p H dt full)
  exact ⟨Z,o,c,a,C,e,U,u,B,b,proof⟩

#print axioms frozen_header
#print axioms header_eq_own
#print axioms actual_handoff
#print axioms one_actual_run
end Paper7.DiagonalCompose.ChronologicalConcrete
