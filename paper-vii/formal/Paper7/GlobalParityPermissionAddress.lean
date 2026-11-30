import Paper7.GlobalParityNativeAddress
import Paper7.NormalBarrierCircuitDegree

/-! The common permission instance has a real three-incidence first-fit
geometry. Every high-word parity in its fixed positive child counts the
models of the same original formula. -/
noncomputable section
namespace Paper7.GlobalParityPermissionAddress
open DefinitionalCNF CNFCloning GlobalParityHamiltonianSource GlobalParityHamiltonianHard
open GlobalParityHamiltonianPermission PermanentEncoding HCSwitch OrdinaryPermissions HCPermissions
open PermissionExposedGeometry
open scoped Classical
theorem raw_width (G:Fin d→Fin d→Bool) (r:Fin d) (K:ℕ):∀c∈template (K:=K) G r,c.length≤3:=by
  intro c hc;rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hc;simpa using (HamiltonianPorts.local_arity G r).1 t ht
  · obtain ⟨t,ht,hc⟩:=List.mem_flatten.mp hc;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc;rcases hc with rfl|rfl <;>simp
def geometry (G:Fin d→Fin d→Bool) (r:Fin d) {K:ℕ} (s:HCPermissions.P (K:=K) G→Bool):Geometry (immutable G r s):=by
  let f:=immutable G r s
  apply PermissionExposedGreedyGeometry.geometry f (Fintype.equivFin _)
  · intro v;rw [NormalBarrier.CircuitOrdinary.occurrences_card];exact FixedClause.signed_degree .. 
  · exact FixedClause.signed_width (template G r) (HCPermissions.atPos _ s) 3 (by decide) (raw_width G r K)
def dim (F:CNF (Fin n)):=N n (padded F).length (PermissionDiagonalOrder.total (padded F))
def root (F:CNF (Fin n)):Fin (dim F):=⟨0,by unfold dim N;omega⟩
def array (F:CNF (Fin n)):=host (table (padded F))
def paint (F:CNF (Fin n)) {K:ℕ} (rep:Edge (loopless (dim F))→Fin K):HCPermissions.P (K:=K) (loopless (dim F))→Bool:=
  bits (fun _=>true) (fun e i=>if i=rep e then gate (array F) e else true)
abbrev actual (F:CNF (Fin n)) {K:ℕ} (rep:Edge (loopless (dim F))→Fin K):=immutable (loopless (dim F)) (root F) (paint F rep)
abbrev layout (F:CNF (Fin n)) {K:ℕ} (rep:Edge (loopless (dim F))→Fin K):=geometry (loopless (dim F)) (root F) (paint F rep)
theorem lowest (F:CNF (Fin n)) {K:ℕ} (rep:Edge (loopless (dim F))→Fin K)
    (pol:ExposureSeats.Units (layout F rep).slot→Bool) (depth p H dt:ℕ):
    (GlobalParityNativeAddress.word (actual F rep) (layout F rep) pol depth
      (PermissionExposedRun.precision (actual F rep) p H dt-1)).val%2=Nat.card {x//Holds F x}%2:=by
  rw [GlobalParityNativeAddress.original];exact congrArg (·%2) (fixed_host F K rep)
#print axioms lowest
end Paper7.GlobalParityPermissionAddress
end
