import Paper7.BackdoorPhysicalTrits
import Paper7.CircuitFeedbackEvaluationOwners

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Data
open CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def incidence (L:Input n r) (j i:ℕ):Bool:=
  if fit:i<n then ((occurrences L)[j]?).any (fun q=>decide ((⟨i,fit⟩:Fin n)∈q.2)) else false

theorem at_ (L:Input n r) (j:Fin (occurrences L).length) (i:Fin n):incidence L j.val i.val=decide (i∈(occurrences L)[j.val].2):=by
  simp [incidence,i.isLt]

def joint (N S table_ I J H:Term k):Formula k:=
  let row:=last k
  let A:=cell table_.up N.up row I.up;let B:=cell table_.up N.up row J.up;let C:=cell table_.up N.up row H.up
  Formula.any S (binary (· && ·) A (binary (· && ·) B C))

def used (N:ℕ) (bits:ℕ→ℕ→Bool) (i j h:ℕ):Bool:=(List.range N).any (fun u=>bits u i && (bits u j && bits u h))

theorem joint_value (N S table_ I J H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (limit n s:ℕ) (bits:ℕ→ℕ→Bool)
    (nw:N.eval v=n) (sz:S.eval v=s) (i:I.eval v<n) (j:J.eval v<n) (h:H.eval v<n)
    (fits:table_.eval v+s*n≤limit) (raw:Board m (table_.eval v) s n bits):
    (joint N S table_ I J H).Yields v m limit (used s bits (I.eval v) (J.eval v) (H.eval v)):=by
  rw [←sz];apply any_results;intro u hu
  let e:=CounterCode.Stmt.Emitter.extend v u
  have pick (A:Term k) (ok:A.eval v<n):(cell table_.up N.up (last k) A.up).Yields e m limit (bits u (A.eval v)):=by
    exact at_cell table_.up N.up (last k) A.up e m limit _ s n u (A.eval v) bits
      (Term.lifted ..) ((Term.lifted ..).trans nw) (last_value ..) (Term.lifted ..) (hu.trans_eq sz) ok fits raw
  exact binary_results _ _ _ (pick I i) (binary_results _ _ _ (pick J j) (pick H h))

theorem used_iff (L:Input n r) (t:Triple n):
    used (occurrences L).length (incidence L) t.first_.val t.second.val t.third.val=true ↔ ∃j U,U∈L j ∧ t.parts⊆U:=by
  simp only [used,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨i,hi,A,B,C⟩
    let q:=(occurrences L)[i]'hi
    have original:q∈occurrences L:=List.getElem_mem hi
    have included (x:Fin n) (xFlag:incidence L i x.val=true):x∈q.2:=by rwa [at_ L ⟨i,hi⟩ x,decide_eq_true_eq] at xFlag
    exact ⟨q.1,q.2,(occurs L q.1 q.2).mp original,by
      intro x hx;rcases (show x=t.first_ ∨ x=t.second ∨ x=t.third by simpa [Triple.parts] using hx) with rfl|rfl|rfl
      · exact included _ A
      · exact included _ B
      · exact included _ C⟩
  · rintro ⟨j,U,mem,sub⟩
    have pos:=(occurs L j U).mpr mem
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp pos
    refine ⟨i,hi,?_,?_,?_⟩
    · rw [at_ L ⟨i,hi⟩ t.first_,eq,decide_eq_true_eq];exact sub ((t.points _).mpr ⟨0,rfl⟩)
    · rw [at_ L ⟨i,hi⟩ t.second,eq,decide_eq_true_eq];exact sub ((t.points _).mpr ⟨1,rfl⟩)
    · rw [at_ L ⟨i,hi⟩ t.third,eq,decide_eq_true_eq];exact sub ((t.points _).mpr ⟨2,rfl⟩)

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Data
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Data.joint_value
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Data.used_iff

