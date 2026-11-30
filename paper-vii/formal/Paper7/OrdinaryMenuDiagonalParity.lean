import Paper7.OrdinaryMenuPermissionTables
import Paper7.OrdinaryMenuDiagonalOriginal
import Paper7.DegreeThreeRegularComplete
import Paper7.AlgebraPrintedWidths

/-! The designated child on a square-size physical permission family is a
parity-counting language. Both directions use actual loopless matrix files.
At the finitely many small sizes the directly counted parity supplies the
specified extension of the language. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Language
open NativeNetwork NativePackets SourceSeats SourceFormula OrdinaryPermissions PermanentEncoding HCSwitch HCPermissions
open OrdinaryMenuPermission DefinitionalCNF CNFCloning DegreeThreeHamiltonian DegreeThreeHamiltonian.SharpMembership
open NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open GlobalParityHamiltonianPermission GlobalParityHamiltonianHard
open scoped Classical
abbrev F₂:=ZMod 2
structure Instance where
  host:Host
  loops:∀v,host.graph.edge v v=false
namespace Instance
abbrev K (p:Instance):=PhysicalCells.printedK p.host.graph.n
def representative (p:Instance):Fin p.K:=⟨0,PrintedWidths.positive_copies _⟩
def formula (p:Instance) (edge:Fin p.host.graph.n→Fin p.host.graph.n→Bool):=
  immutable (loopless p.host.graph.n) p.host.root
    (bits (fun _=>true) (fun e i=>if i=p.representative then gate edge e else true))
abbrev shell (p:Instance):=p.formula (fun _ _=>false)
abbrev actual (p:Instance):=p.formula p.host.graph.edge
theorem incidence (p:Instance):incidences p.shell=incidences p.actual:=HCPermissions.invariant ..
theorem exact_formula (p:Instance):Nat.card (model p.actual)=Nat.card p.host.Cycles:=by
  change Nat.card (model (immutable (loopless p.host.graph.n) p.host.root (bits (fun _=>true)
    (fun e i=>if i=(fun _=>p.representative) e then gate p.host.graph.edge e else true))))=_
  rw [Nat.card_eq_fintype_card,HCPermissions.full_cube (loopless p.host.graph.n) p.host.root (fun _=>p.representative),←Nat.card_eq_fintype_card]
  exact (Nat.card_congr (filtered p.host.graph.edge p.loops)).trans (Nat.card_congr (selections p.host.graph.edge)).symm
abbrev own (p:Instance):=sideOwner p.shell
abbrev tensors (p:Instance):=OrdinaryMenuPermission.signed (A:=F₂) p.shell p.actual
def size_ (p:Instance):=Fintype.card (Nodes p.shell)
def dimension (p:Instance):=Schedule.dim p.size_ (Fintype.card (Position p.shell))
def child (p:Instance) (k:ℕ) (active:p.dimension=k+2) (z:F₂):F₂:=
  contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) z
    (packed p.own p.size_ k active p.tensors) (owners_ p.own p.size_ k active p.tensors 0) (ZeroMode.empty _ 0 0) (γ k 0))
theorem child_value (p:Instance) (k:ℕ) (active:p.dimension=k+2) (z:F₂):
    p.child k active z=(Nat.card p.host.Cycles:F₂):=by
  have two:(2:F₂)=0:=by decide
  unfold child packed owners_
  rw [same_parity _ _ _ _ _ _ _ _ two z,if_pos rfl,OrdinaryMenuPermission.value _ _ p.incidence,p.exact_formula]
def designation (p:Instance) (z:F₂):F₂:=if h:2≤p.dimension then p.child (p.dimension-2) (by omega) z else (Nat.card p.host.Cycles:F₂)
theorem designation_eq (p:Instance) (z:F₂):p.designation z=(Nat.card p.host.Cycles:F₂):=by
  unfold designation;split
  · exact p.child_value ..
  · rfl
end Instance
/-- The language has a total parity-#P extension to all input strings. It
agrees on all actual matrix files and the fixed active-size designation. -/
theorem complete:∃F:Input→ℕ,SharpP F ∧ (∀p:Instance,∀z:F₂,(F (Fields.word p.host.raw):F₂)=p.designation z) ∧
    ∀f:Input→ℕ,SharpP f→∃p:Input→Instance,Prints Fields.bits (fun x=>(p x).host.raw) ∧
      ∀x,Regular.Matrix.admissible (p x).host ∧ ∀z:F₂,(p x).designation z=(f x:F₂):=by
  obtain ⟨F,mem,eval_,hard⟩:=Regular.Matrix.complete
  refine ⟨F,mem,fun p z=>by rw [eval_,p.designation_eq],fun f hf=>?_⟩
  obtain ⟨p,file,law⟩:=hard f hf
  let lifted (x:Input):Instance:=⟨p x,(law x).1.2.1⟩
  exact ⟨lifted,file,fun x=>⟨(law x).1,fun z=>by rw [Instance.designation_eq];exact congrArg (fun n:ℕ=>(n:F₂)) ((eval_ (p x)).symm.trans (law x).2)⟩⟩
end Paper7.OrdinaryMenuDiagonal.Language
#print axioms Paper7.OrdinaryMenuDiagonal.Language.Instance.child_value
#print axioms Paper7.OrdinaryMenuDiagonal.Language.complete
