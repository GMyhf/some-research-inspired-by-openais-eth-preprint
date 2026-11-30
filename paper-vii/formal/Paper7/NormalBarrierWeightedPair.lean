import Paper7.NormalBarrierWeightedObservations
import Paper7.NormalBarrierOwnedMap
import Paper7.NormalBarrierOwnedProbability

/-! An actual unsatisfiable host and an odd single-witness host share
the same fixed padding. Their residue roots differ for every public
nonzero seed, but all adaptive low-bit menu transcripts coincide. -/
noncomputable section
namespace Paper7.NormalBarrier.WeightedObservations
open OwnedLocals NativeNetwork NativePackets SourceHost SourceSeats SourceFilling
open scoped BigOperators Classical
variable {E S R K J : Type} [Fintype E] [Fintype S] [DecidableEq S]
  [CommRing R] [Algebra TruncatedProbeMenu.Base R] [Fintype J]
  [Field K] [CharP K 2] {a h w : ℕ}

def original (H : Model E S w) : Payload H := ⟨H.table⟩
def erased (H : Model E S w) : Payload H := ⟨fun _ _ _=>false⟩

variable (H : Model E S w) (l : S→Word a 64) (c : E→Word a 64) (ha : 0<a)
  (fit : ∀u v,adjust (oldLoad H.incidence l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))

omit ha fit [Algebra TruncatedProbeMenu.Base R] in
theorem erased_root (s₀ : S) (z : Fin w→R) :
    contraction (padded (h:=h) (erased H).model l c z)=0 := by
  rw [padded_root]
  exact false_table H s₀ z

omit ha fit [Algebra TruncatedProbeMenu.Base R] [Fintype J] in
theorem single_root (φ : R→+*K) (A : Finset (Fin w)) (one : Odd (extensions H A).card)
    (reject : ∀B,B≠A→(extensions H B).card=0) (z : Fin w→R) (nz : ∀i,φ (z i)≠0) :
    φ (contraction (padded (h:=h) (original H).model l c z))≠0 := by
  rw [padded_root,map_contract]
  exact single_good H A one reject (φ ∘ z) nz

theorem indistinguishable (B : Module.Basis J TruncatedProbeMenu.Base R)
    (program : Adaptive.Algorithm (Request R J a h w (edgeCount (R:=R) H l c ha fit)) Bool) :
    Adaptive.evaluate (read H l c ha fit B) (erased H) program=
      Adaptive.evaluate (read H l c ha fit B) (original H) program ∧
    Adaptive.path (read H l c ha fit B) (erased H) program=
      Adaptive.path (read H l c ha fit B) (original H) program :=
  adaptive H l c ha fit B program (erased H) (original H)

end Paper7.NormalBarrier.WeightedObservations
#print axioms Paper7.NormalBarrier.WeightedObservations.single_root
#print axioms Paper7.NormalBarrier.WeightedObservations.indistinguishable
