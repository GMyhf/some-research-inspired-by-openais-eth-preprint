import Paper7.OrdinaryMenuBareRestrictedGraph
import Paper7.OrdinaryMenuBareQueryBound
import Paper7.OrdinaryMenuRootRecovery

/-! The original nonadaptive high-bit list recovers the full count on each actual permission host directly from the bare source. Restricted hosts use the first positive permission per arc and count unrooted Hamiltonian cycles on their own vertex set. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NormalBarrier.QuotientRecovery LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob
open NativeDfsControl NativeDfsControl.Files NativeValueOracle OrdinaryMenuDiagonal CircuitLanguages
attribute [local irreducible] Prints Computes
private abbrev three_ : 3≤3:=by decide

theorem restricted_replies {K:Files.Word→Bool} (ok:Correct K) (a:Host) (permitted:restricted a.val):
    (batch a).map K=RootJob.answers three_ (root a):=by
  rw [batch,RootJob.answers,List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i=>ok ⟨a,i⟩ permitted))

abbrev RestrictedHost:={a:Host//restricted a.val}

theorem restricted_file {T:Files.Word→Bool} (accurate:Correct T):
    Prints (fun a:RestrictedHost=>pair (file a.val) ((batch a.val).map T))
      (fun a=>Fields.natField (root a.val).models):=by
  let s:=fun a:RestrictedHost=>pair (file a.val) ((batch a.val).map T)
  let r:=fun a:RestrictedHost=>root a.val
  have header:Prints s (RootJob.raw∘r):=(copy s).first.then_ (declared.reindex Subtype.val)
  have bits:Prints s (RootJob.answers three_∘r):=
    (copy s).second.congr (fun a=>restricted_replies accurate a.val a.property)
  exact (header.both bits).then_ ((recovered three_).reindex r)

theorem cycle_files {T:Files.Word→Bool} (accurate:Correct T):
    Prints (file∘(Subtype.val:RestrictedHost→Host)) (fun a=>FoldFiles.frames (batch a.val)) ∧
    Prints (fun a:RestrictedHost=>pair (file a.val) ((batch a.val).map T))
      (fun a=>Fields.natField (Nat.card (GlobalParityHamiltonianHard.Supported (PermissionRaw.OriginalGraph.graph a.val.val)))):=
  ⟨listed.reindex Subtype.val,(restricted_file accurate).congr (fun a=>congrArg Fields.natField (original_count a.val a.property))⟩

#print axioms restricted_replies
#print axioms restricted_file
#print axioms cycle_files
end Paper7.OrdinaryMenuPublic.FixedSigns
