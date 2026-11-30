import Paper7.PermissionBareRankedSource
import Paper7.AlgebraPermissionExposedNamedIncidence

/-! The physical complement and every allocated source segment are
fixed by the original numerical signed CNF. No assignment or vacancy
permutation is supplied to the machine. -/
namespace Paper7.PermissionExposedNativeSlots
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedGeometry PermissionExposedFirstFit
  SourceSeats ExposureSeats PermissionExposedBucketEndpoint PermissionExposedRawLayoutFile
  PermissionBareWholeSlots PermissionBareSegmentAddress PermissionBareVacantRows PermissionBareSeedFields
  PermissionBareRankedSource
open scoped Classical

variable {n:ℕ} (G:CNF (Fin n))
def geo (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3):Geometry G:=
  PermissionExposedGreedyGeometry.geometry G (ids n) small three
def old:Fin (total G)≃Position G:=(numbering G).symm
def es:ℕ→Pair (labels (k G)):=endpoint (q:=bins_ G) G
def holes:=holeCount (slots_ G) (total G) (slots_ G) (es G)
theorem fits (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
    (i:Fin (total G)) (a:Bool):ordinal (slots_ G) (es G) i.val a<slots_ G:=
  ordinal_lt (slots_ G) _ _ (es G) a (PermissionExposedGreedyGeometry.room_ G)
    (fun r=>((monotone_mass (es G) r) i.isLt).trans (sparse (PermissionExposedGreedyGeometry.sourceOwner G (ids n)) 3
      (PermissionExposedGreedyGeometry.degree G (ids n) small three) r))

theorem names (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
    (i:Fin (total G)) (a:Bool):
    seed ((geo G small three).slot (old G i,a))=wire (slots_ G) (es G) (slots_ G) (i.val,a):=by
  let own:=PermissionExposedGreedyGeometry.sourceOwner G (ids n)
  let degree:=PermissionExposedGreedyGeometry.degree G (ids n) small three;let room:=PermissionExposedGreedyGeometry.room_ G
  change seed (assignment (k G) (b G) 3 own degree room ((numbering G ((numbering G).symm i)),a))=_
  rw [Equiv.apply_symm_apply];exact assigned_ (k G) (b G) 3 own degree room i a

def vacant_:=vacant (slots_ G) (total G) (es G) (slots_ G)
theorem is_free (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
    (u:Segment (k G) 64 (b G)):vacant_ G (seed u)=true↔u∉Set.range (geo G small three).slot:=
  in_rank (old G) (geo G small three).slot (es G) (fits G small three) (names G small three) u
noncomputable def unused (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3):
    Fin (holes G)≃Vacant (geo G small three).slot:=
  (ranked (geo G small three).slot (vacant_ G) (is_free G small three)).symm
theorem unused_rank (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3) (j:Fin (holes G)):
    vacant_ G (seed ((unused G small three j).val))=true ∧
      PermissionExposedCompactRank.rank (vacant_ G) (seed ((unused G small three j).val))=j.val:=
  reading (geo G small three).slot (vacant_ G) (is_free G small three) j

#print axioms names
#print axioms unused_rank
end Paper7.PermissionExposedNativeSlots
