import Paper7.OrdinaryMenuBareAllRoots
import Paper7.OrdinaryMenuBareMatrixOrders

/-! On the permissions of a square graph at its own original order, the single ordinary batch and decoder recover the count of that graph on every size, including finite direct computation. The input here is the original headerless sign file. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns.AllRoots
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OrdinaryMenuDiagonal OrdinaryMenuDiagonal.PermissionRaw OrdinaryPermissions GlobalParityHamiltonianHard
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form GlobalParitySignedHost.raw

structure OwnGraph where
  d:ℕ
  adjacency:Fin (d+1)→Fin (d+1)→Bool
  noLoop:∀v,adjacency v v=false

def ownFile (g:OwnGraph):PermissionRaw.Job:=OriginalGraph.ofGraph g.adjacency

theorem own_count (g:OwnGraph):exactCount (ownFile g)=Nat.card (Supported g.adjacency):=by
  let fixed_:=restricted_matrix g.adjacency
  exact (OriginalGraph.count (ownFile g) fixed_.1 fixed_.2).trans
    (congrArg (fun h=>Nat.card (Supported h)) (OriginalGraph.own_matrix g.adjacency g.noLoop))

attribute [local irreducible] ownFile questions FoldFiles.frames PermissionRaw.source

theorem at_original_order:∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧
    LiteralFiles.OriginalAllSizes.BareAt T ∧
    Prints (PermissionRaw.source∘ownFile) (fun g=>FoldFiles.frames (questions (ownFile g))) ∧
    Prints (answered T∘ownFile) (fun g=>Fields.natField (Nat.card (Supported g.adjacency))):=by
  obtain ⟨T,upper,small,read⟩:=Original.one_all
  have batch_:=listed_all.reindex ownFile
  have batch_eq:(fun j:PermissionRaw.Job=>FoldFiles.frames (questions j))∘ownFile=
      (fun g=>FoldFiles.frames (questions (ownFile g))):=rfl
  rw [batch_eq] at batch_
  exact ⟨T,upper,LiteralFiles.OriginalAllSizes.bare_at small read,batch_,
    ((recovered_all read).reindex ownFile).congr (fun g=>congrArg Fields.natField (own_count g))⟩

#print axioms own_count
#print axioms at_original_order
end Paper7.OrdinaryMenuPublic.FixedSigns.AllRoots
