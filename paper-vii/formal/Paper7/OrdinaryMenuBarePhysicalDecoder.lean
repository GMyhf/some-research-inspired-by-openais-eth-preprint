import Paper7.OrdinaryMenuBareBatchDomain
import Paper7.OrdinaryMenuBareOriginalOrders

/-! Physical correctness on the named high-bit addresses alone suffices for the original batch decoder. This holds for every extension of those answers to all words, for every raw permission input and every graph at its own order. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open LiteralFiles LiteralFiles.OriginalAllSizes OrdinaryMenuDiagonal OrdinaryMenuDiagonal.PermissionRaw
open GlobalParityHamiltonianHard
attribute [local irreducible] Prints Computes PermissionRaw.source root AllRoots.questions AllRoots.ownFile

private theorem same_on_batch {T U:Files.Word→Bool} (left:BareAt T) (right:BareAt U)
    (a:Host) (w:Files.Word) (member:w∈batch a):T w=U w:=by
  obtain ⟨t,k,c,i,hi,word⟩:=(PublicQueries.occurs (root a).l (file a) w).mp ((exact_batch a w).mp member)
  have one:=left a.val (root a).l (root_formula a) t k c i hi
  have two:=right a.val (root a).l (root_formula a) t k c i hi
  exact (congrArg T word).symm.trans ((one.trans two.symm).trans (congrArg U word))

theorem read_on_physical {T:Files.Word→Bool} (valid:BareAt T) (q:Query):T (address_ q)=answer q:=by
  obtain ⟨U,_,small,read⟩:=Original.one_all
  have asked:address_ q∈batch q.1:=List.mem_ofFn.mpr ⟨q.2,rfl⟩
  exact (same_on_batch valid (bare_at small read) q.1 (address_ q) asked).trans (read q)

theorem physical_decoder {T:Files.Word→Bool} (valid:BareAt T):
    Prints PermissionRaw.source (fun j=>FoldFiles.frames (AllRoots.questions j)) ∧
    Prints (AllRoots.answered T) (fun j=>Fields.natField (AllRoots.exactCount j)) ∧
    Prints (AllRoots.answered T∘AllRoots.ownFile)
      (fun g=>Fields.natField (Nat.card (Supported g.adjacency))):=by
  have decode:=AllRoots.recovered_all (read_on_physical valid)
  exact ⟨AllRoots.listed_all,decode,(decode.reindex AllRoots.ownFile).congr
    (fun g=>congrArg Fields.natField (AllRoots.own_count g))⟩

#print axioms same_on_batch
#print axioms read_on_physical
#print axioms physical_decoder
end Paper7.OrdinaryMenuPublic.FixedSigns
