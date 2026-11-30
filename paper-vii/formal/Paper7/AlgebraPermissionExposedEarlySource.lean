import Paper7.AlgebraPermissionExposedNamedCount
import Paper7.AlgebraPermissionExposedEarlyWord

/-! The reply payload is genuinely empty whenever the query printer
takes its early exit. The same input still includes the original
signed formula and the measured declarative dimensions. -/
namespace Paper7.PermissionExposedEarlySource
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedNamedIncidence PermissionExposedGeometry PermissionTransferRank
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable

variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
noncomputable def data (g:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):List Bool:=
  if h=0 ∨ []∈F then PermissionExposedRawPostCore.preBytes F else PermissionExposedNamedPost.input F g full j p P dt
noncomputable def source (g:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):Input:=
  RawFamily.binarySource (by decide:7≤252) (PermissionExposedRawPostFile.dim F p P dt) (data F g full j p P dt)

theorem old (g:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):
    view (memory (data F g full j p P dt)) (n+1) (write F).length=write F:=by
  have common (rest:List Bool):view (memory (PermissionExposedRawPostCore.preBytes F++rest)) (n+1) (write F).length=write F:=by
    unfold PermissionExposedRawPostCore.preBytes
    rw [List.append_assoc]
    have size_:(PermissionExposedPostState.blanks n).length=n+1:=List.length_replicate
    have tail_:=suffix_view (PermissionExposedPostState.blanks n) (write F++rest) 0 (write F).length
    rw [size_,Nat.add_zero] at tail_
    apply tail_.trans
    rw [view_ofFn];apply Eq.trans _ (List.ofFn_get (write F))
    apply congrArg List.ofFn;funext i
    rw [Nat.zero_add,prefix_memory _ rest _ i.isLt]
    exact memory_at _ i
  rw [data];split
  · simpa only [List.append_nil] using common []
  · exact common _

private theorem card_eq (T:Type*) (a b:Fintype T):@Fintype.card T a=@Fintype.card T b:=
  congrArg (@Fintype.card T) (Subsingleton.elim a b)

theorem zero (empty:[]∈F):PermissionExposedModelCount.source F=0:=by
  unfold PermissionExposedModelCount.source
  apply Eq.trans (card_eq _ _ (WeightedCNF.modelsFintype F))
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun x=>Bool.noConfusion (x.property [] empty)⟩
theorem no_edges (edge:h=0):PermissionExposedModelCount.source F=if []∈F then 0 else 2^n:=by
  split
  · exact zero F (by assumption)
  · have solved:=(PermissionExposedOriginalBudget.constants F (by assumption) edge).2
    rw [Fintype.card_fin] at solved
    unfold PermissionExposedModelCount.source
    exact (card_eq _ _ _).trans solved

#print axioms old
#print axioms no_edges
end Paper7.PermissionExposedEarlySource
