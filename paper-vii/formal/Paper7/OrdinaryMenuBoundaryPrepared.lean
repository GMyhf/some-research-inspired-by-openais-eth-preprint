import Paper7.OrdinaryMenuBoundedRows
import Paper7.OrdinaryMenuBoundaryWordFiles
import Paper7.OrdinaryMenuBoundaryRowFiles
import Paper7.OrdinaryMenuLiteralDegree

/-! Print every record of a complete numerical positive-only probe
from the original bounded-occurrence width-three formula together with
its prescribed numerical mode and field header. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical
open LiteralFiles CNFCloning SourceFormula SourceSeats NativeNetwork NativePhysicalSlots
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical OrdinaryMenuProbe
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev Left (n : Physical) (v : n.obj.N.V) := {e:n.obj.N.E//n.obj.N.left e=v}
abbrev Right (n : Physical) (v : n.obj.N.W) := {e:n.obj.N.E//n.obj.N.right e=v}
theorem left_degree (n : Physical) (δ : ℕ) (three : 3≤δ)
    (bound : ∀x,Fintype.card (Fiber n.p.F x)≤δ) (v : n.obj.N.V) : Fintype.card (Left n v)≤δ := by
  rcases v with v|u
  · let e : Left n (.inl v)≃ oldRows n.p v:=Fibres.inl _ _ _
    exact (Fintype.card_congr e).trans_le (original_degree n.p δ three bound v)
  · let e : Left n (.inr u)≃Unit:=(Fibres.inr _ _ _).trans (Fibres.unique u)
    rw [Fintype.card_congr e,Fintype.card_unit]
    omega
theorem right_degree (n : Physical) (v : n.obj.N.W) : Fintype.card (Right n v)=2 := by
  cases v with
  | inl v =>
    let e : Right n (.inl v)≃Bool:=(Fibres.inl _ _ _).trans (Fibres.pair v)
    exact (Fintype.card_congr e).trans Fintype.card_bool
  | inr u =>
    let e : Right n (.inr u)≃Bool:=(Fibres.inr _ _ _).trans (Fibres.pair u)
    exact (Fintype.card_congr e).trans Fintype.card_bool
theorem left_count (v : Tables.Site true) : Tables.count v=Fintype.card (Left v.1 (v.1.obj.lefts v.2)) := by
  let e : Fin (Tables.count v)≃Left v.1 (v.1.obj.lefts v.2) :=
    (Fibres.catalog (Tables.hit true v)).trans (v.1.obj.edges.subtypeEquiv (fun _=>decide_eq_true_iff))
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr e)
theorem right_count (v : Tables.Site false) : Tables.count v=2 := by
  let e : Fin (Tables.count v)≃Right v.1 (v.1.obj.rights v.2) :=
    (Fibres.catalog (Tables.hit false v)).trans (v.1.obj.edges.subtypeEquiv (fun _=>decide_eq_true_iff))
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (right_degree ..))

structure Bounded (δ : ℕ) where
  physical : Physical
  occurrences : ∀x,Fintype.card (Fiber physical.p.F x)≤δ
namespace Bounded
variable {δ : ℕ}
abbrev target (x : Bounded δ) := x.physical.obj
def raw (x : Bounded δ) := x.physical.raw
abbrev Site (b : Bool) := Target.Places (target (δ:=δ)) b
def forget (b : Bool) (v : Site (δ:=δ) b) : Tables.Site b := ⟨v.1.physical,v.2⟩
private theorem physical_site (b:Bool) (u:Site (δ:=δ) b):
    Target.site obj b (forget b u)=Target.site target b u:=by cases b <;> rfl

private theorem limited (three:3≤δ) (b:Bool) (v:Site (δ:=δ) b):
    (Target.site obj b (forget b v)).k≤δ:=by
  cases b with
  |false=>exact (right_count (forget false v)).trans_le (by omega)
  |true=>exact (left_count (forget true v)).trans_le (left_degree _ δ three v.1.occurrences _)

attribute [local irreducible] Boundary.target in
theorem vertices (three:3≤δ) (b:Bool):
    Prints (Target.rawSites raw (target (δ:=δ)) b) (fun v=>(Target.site target b v).spec):=by
  have out:=Vertex.record_under (Tables.src b) (Target.site obj b) (forget (δ:=δ) b) δ (limited three b)
    (actual_ports b).1 (actual_ports b).2 (Tables.output b)
  exact out.congr (fun v=>congrArg Vertex.spec (physical_site b v))

private theorem dimensions_of (n:Bounded δ):
    tuple ![n.physical.d.s,n.physical.d.w,n.physical.d.ell]=tuple ![n.target.s,n.target.w,n.target.ell]:=rfl

attribute [local irreducible] Boundary.target in
theorem prepared (three:3≤δ):Prints (raw (δ:=δ)) (Target.source∘target):=by
  let f:=physical (δ:=δ)
  let e:=fun z:At (fun n:Bounded δ=>n.physical.obj.m)=>(⟨z.1.physical,z.2⟩:Port)
  exact Target.physical_record raw target (widths.1.reindex f) (widths.2.1.reindex f) (widths.2.2.reindex f)
    (header_.reindex f) ((dimensions.reindex f).congr dimensions_of) (vertices three) (records.reindex e)

end Bounded
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.left_count
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.right_count
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Bounded.prepared
