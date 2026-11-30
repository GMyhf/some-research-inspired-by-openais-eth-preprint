import Paper7.GlobalParityCompleteHost
import Paper7.GlobalParityOrderedModels

/-! The exact numbered file has the same models as the immutable physical
Hamiltonian instance. The variable identifications preserve every root,
and the positive and negative columns use their original signs. -/
noncomputable section
namespace Paper7.GlobalParitySignedModels
open DefinitionalCNF OrdinaryPermissions CNFCloning HCPermissions PermanentEncoding HCSwitch
open GlobalParityCompleteHost GlobalParityHostTruthIdentity GlobalParityChronologicalNames
open GlobalParityOrderedPermissions GlobalParityPermissionNumbers GlobalParityOrderedModels
open scoped Classical
variable (d:ℕ) (K:ℕ)
abbrev w (d:ℕ):=Nat.clog 2 (d+1)
variable (neg:Edge (loopless (d+1))→Bool) (pos:Edge (loopless (d+1))→Fin K→Bool)
def plain:=base d (w d) K (bits neg pos)
def whole:=form d (w d) K (bits neg pos)
theorem same (y):Holds (plain d K neg pos) y ↔ Holds (HCPermissions.raw (loopless (d+1)) 0 neg pos) y:=by
  let A:=F d (w d);let O:=firstOrder A (id_ d (w d));let pick_:=GlobalParitySignedHost.marked A d K (picked d (w d) K)
  change Holds (body _ (GlobalParityCloneOrders.formula A O) pick_ wanted (bits neg pos)) y ↔
    Holds (add (encode A) pick_ wanted (bits neg pos)) y
  rw [pointwise,add_iff,add_iff,GlobalParityCloneOrders.pointwise A O]
def originalModels {V:Type} [Fintype V] [DecidableEq V] (A:CNF V) (names:V≃Fin t) (d K:ℕ)
    (pick_:Pin (Edge (loopless (d+1))) K→V) (s:Pin (Edge (loopless (d+1))) K→Bool):
    model (encoded A names d K pick_ s)≃model (GlobalParitySignedHost.raw A names d K pick_ s):=
  GlobalParityOrderedModels.models_ _ (fun v=>all_raw A names d K pick_ s v)
def models:model (whole d K neg pos)≃model (immutable (loopless (d+1)) 0 (bits neg pos)):=
  ((originalModels (F d (w d)) (id_ d (w d)) d K (picked d (w d) K) (bits neg pos)).trans
    (Equiv.subtypeEquivRight (same d K neg pos))).trans (model_fixed (loopless (d+1)) 0 neg pos).symm
theorem width_ (s:Pin (Edge (loopless (d+1))) K→Bool):∀c∈base d (w d) K s,c.length≤3:=by
  intro c hc;rcases List.mem_append.mp hc with old|new
  · obtain ⟨C',hC,rfl⟩:=List.mem_map.mp old
    rw [List.length_map]
    rcases List.mem_append.mp hC with root_|links
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp root_;rw [List.length_ofFn]
      exact (TruthCNF.output_size (C d (w d)).body (C d (w d)).output).2 _ (List.getElem_mem _)
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp links;exact (by decide:2≤3)
  · obtain ⟨part,hp,hc⟩:=List.mem_flatten.mp new;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc;rcases hc with rfl|rfl <;>simp
#print axioms models
#print axioms width_
end Paper7.GlobalParitySignedModels
end
