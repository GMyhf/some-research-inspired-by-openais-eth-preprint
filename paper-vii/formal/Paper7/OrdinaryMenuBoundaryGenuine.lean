import Paper7.OrdinaryMenuBoundaryEndpoints
import Paper7.OrdinaryMenuBoundaryTarget
import Paper7.OrdinaryMenuPortProgram

/-! A physical positive-only probe with the actual integral coefficient
ring and signed ordinary formula. The same slot program yields both
incident vertex names and the input literal sign at that real edge. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal
open LiteralFiles SourceSeats SourceFormula SourceHost NativeNetwork NativePackets CNFCloning OrdinaryMenuCore.Padded
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuProbe
open scoped Classical
attribute [local irreducible] Prints Computes
structure Physical where
  p : Formula
  active : 0<ar p
  scarce : ∀x y,16*originalLoad p x y<height_ p
  d : Probe.Data
  t : FinitePrecision.Word (ar p+1)
namespace Physical
abbrev table_ (n : Physical) := physicalTable n.p.F (fun _ _=>(1:Integral n.d.s n.d.ell))
abbrev obj (n : Physical) := Boundary.target (sideOwner n.p.F) (rows n.p) (cols n.p) (places n.p)
  (NamedD.nodes n.p.F (Order.fin n.p.n)) n.active n.scarce n.d n.table_ n.t
def raw (n : Physical) := pair (LiteralFiles.source n.p) (pair n.d.source (tally n.t.val))
theorem widths : Num raw (fun n=>n.obj.v) ∧ Num raw (fun n=>n.obj.c) ∧ Num raw (fun n=>n.obj.m) := by
  let rd := (copy raw).first
  let read := fun (f:Formula→ℕ) (proof:Num LiteralFiles.source f)=>rd.then_ (proof.reindex Physical.p)
  have rows_ := Capped.totalize (plus (read _ old_size).computes (mul (read _ new_units).computes (const raw 2)))
  have cols_ := Capped.totalize (plus (read _ occurrences).computes (read _ new_units).computes)
  have w := (read _ label_file).computes
  have c := (read _ copy_file).computes
  exact ⟨rows_,cols_,Capped.totalize (mul (mul (mul w w) (mul c (const raw 4))) (read _ length_file).computes)⟩
abbrev Port := At (fun n:Physical=>n.obj.m)
def port := indexed raw (fun n:Physical=>n.obj.m)
def slot (v : Port) : Slot :=
  ⟨v.1.p,v.1.active,v.1.scarce,(seats (ar v.1.p) 64 (copies_ v.1.p)).name v.2⟩
theorem position (v : Port) : (slot v).geo.ord=v.2 := (seats _ _ _).name.symm_apply_apply v.2
theorem source_ : Prints port (Slot.raw∘slot) := by
  apply ((copy port).first.first.both (copy port).second).congr
  intro v
  exact congrArg (fun j=>pair (LiteralFiles.source v.1.p) (tally j.val)) (position v).symm
theorem same_wire (v : Port) : Endpoints.name (Endpoints.placed (slot v))=v.1.obj.edges v.2 :=
  (slot v).wireNames.name.apply_symm_apply (slot v).drawn
theorem row_index (v : Port) : (Endpoints.rowID (Endpoints.placed (slot v))).val=
    (v.1.obj.lefts.symm (v.1.obj.N.left (v.1.obj.edges v.2))).val := by
  change ((Endpoints.rowOrder _).name.symm (Sum.map _ id (Endpoints.name _))).val=_
  rw [same_wire]
  rfl
theorem col_index (v : Port) : (Endpoints.colID (Endpoints.placed (slot v))).val=
    (v.1.obj.rights.symm (v.1.obj.N.right (v.1.obj.edges v.2))).val := by
  change ((Endpoints.colOrder _).name.symm (Sum.map Prod.fst Prod.fst (Endpoints.name _))).val=_
  rw [same_wire]
  rfl
theorem incidence (b : Bool) : Num port (fun v:Port=>if b then
    (v.1.obj.lefts.symm (v.1.obj.N.left (v.1.obj.edges v.2))).val
    else (v.1.obj.rights.symm (v.1.obj.N.right (v.1.obj.edges v.2))).val) := by
  cases b
  · exact (source_.then_ (Endpoints.entries.2.1.reindex slot)).congr (fun v=>congrArg tally (col_index v))
  · exact (source_.then_ (Endpoints.entries.1.reindex slot)).congr (fun v=>congrArg tally (row_index v))
theorem signs : Flag port (fun v:Port=>Endpoints.bit v.1.p (v.1.obj.edges v.2)) :=
  source_.then_ (Endpoints.entries.2.2.reindex slot)
theorem actual_ports (b : Bool) :
    Num (Target.rawSites raw obj b) (fun v=>(Target.site obj b v).k) ∧
    Num (Vertex.portSrc (Target.rawSites raw obj b) (Target.site obj b))
      (fun v:Vertex.Port (Target.site obj b)=>((Target.site obj b v.1).ids v.2).val) :=
  ⟨PortProgram.arity raw obj widths.2.2 incidence b,PortProgram.pointer raw obj widths.2.2 incidence b⟩
theorem root (n : Physical) : contraction n.obj.N=
    (Fintype.card {x:Fin n.p.n→Bool//DefinitionalCNF.Holds n.p.F x}:Integral n.d.s n.d.ell) := by
  have same:=SourceFormula.padded_formula n.p.F (fun _ _=>(1:Integral n.d.s n.d.ell))
    (rows n.p) (cols n.p) (SourceSeats.height (ar n.p) (copies_ n.p))
  exact same.trans (by simp)

end Physical
end Paper7.OrdinaryMenuPublic.Boundary.Literal
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.incidence
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.signs
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.actual_ports
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.root
