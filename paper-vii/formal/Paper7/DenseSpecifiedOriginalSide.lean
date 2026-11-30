import Paper7.DenseChildOriginalFactors
import Paper7.NativeDfsStoredPacketPins

/-! Interpret the unmodified finite-precision numerical table in the
numbering on the physical root. Equality of incidence identifiers is
the only graph-to-table transport. -/
noncomputable section
namespace Paper7.DenseChild
open DenseCreation NativeDfsLeaf.RingFiles FinitePrecision ProductContraction CreatedFactors
open scoped BigOperators

structure SideChart (u:SideInput) {V:ℕ} (owner:Fin u.m→Fin V) where
  vertices : u.side.vertices=V
  align : ∀j,(u.side.owner j).val=(owner j).val

variable {u:SideInput} {V:ℕ} {owner:Fin u.m→Fin V} (q:SideChart u owner)
def SideChart.name (v:Fin V):Fin u.side.vertices:=Fin.cast q.vertices.symm v
theorem SideChart.equiv_at (v:Fin V) (e:Fin u.m):owner e=v ↔ u.side.owner e=q.name v := by
  constructor <;> intro eq_
  · apply Fin.ext;exact (q.align e).trans (congrArg Fin.val eq_)
  · apply Fin.ext;exact (q.align e).symm.trans (congrArg Fin.val eq_)
def SideChart.ports (v:Fin V):Ports owner v≃Ports u.side.owner (q.name v) :=
  Equiv.subtypeEquiv (Equiv.refl _) (q.equiv_at v)
def SideChart.table (v:Fin V) (x:Ports owner v→Bool):Word u.p :=
  u.tables (Equiv.refl _) (q.name v) (fun e=>x ((q.ports v).symm e))
def SideChart.promised (_q:SideChart u owner) : Prop:=
  (∀v,Valid u.b (u.tables (Equiv.refl _) v)) ∧ ∀v,0<Fintype.card (Ports u.side.owner v)

theorem SideChart.local_value (s w:ℕ) (good:q.promised) (v:Fin V) (x:Ports owner v→Bool) :
    ((q.table v x).val:Element s w 1)=∏j:Ports owner v,(u.weighed w j.val (x j):Element s w 1) := by
  let Y:=fun k:Ports u.side.owner (q.name v)=>x ((q.ports v).symm k)
  have same:=u.vertex_at (Equiv.refl _) s w (q.name v) Y (good.1 _) (good.2 _)
  change ((u.tables (Equiv.refl _) (q.name v) Y).val:Element s w 1)=_
  rw [←same]
  apply Fintype.prod_equiv (q.ports v).symm
  intro i
  rfl

end Paper7.DenseChild
#print axioms Paper7.DenseChild.SideChart.local_value
