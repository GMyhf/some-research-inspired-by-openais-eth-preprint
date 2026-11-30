import Paper7.OrdinaryMenuRegularHardGraphs
import Paper7.OrdinaryMenuRegularOwnSigns
import Paper7.OrdinaryMenuPermissionLinearOrder

/-! Every physical arc on the hard image refers to the very same planar cubic matrix produced by the original regular gadget construction. The high-query and exposed-layout reductions share the byte printer of this image. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularImage
open DegreeThreeHamiltonian OrdinaryMenuPublic OrdinaryMenuPublic.FixedSigns OrdinaryMenuPublic.LiteralFiles
open OrdinaryMenuPublic.LiteralFiles.Layout OrdinaryMenuDiagonal.PermissionRaw GlobalParityHamiltonianHard
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form GlobalParitySignedHost.raw

def job (p:Compiler.Input):PermissionRaw.Job:=OriginalGraph.ofGraph (Regular.Matrix.output p).edge

theorem identity (p:Compiler.Input) (valid:Regular.Matrix.admissible (Regular.Matrix.host p)):
    (job p).d+1=(Regular.Matrix.host p).graph.n ∧ OriginalGraph.graph (job p)=(Regular.Matrix.output p).edge ∧ restricted (job p):=
  ⟨rfl,OriginalGraph.own_matrix _ valid.2.1,restricted_matrix _⟩

theorem cycles (p:Compiler.Input) (valid:Regular.Matrix.admissible (Regular.Matrix.host p)):
    Nat.card (OrdinaryPermissions.model (formula (job p)).F)=Nat.card (Regular.Matrix.host p).Cycles:=by
  obtain ⟨_,edges,neg,positive⟩:=identity p valid
  rw [OriginalGraph.count (job p) neg positive,edges]
  exact (Nat.card_congr (selections (Regular.Matrix.output p).edge)).symm

private def onHost (j:PermissionRaw.Job) (on_:minimum 3≤lam (formula j)):Host:=⟨j,on_⟩

private theorem required {n:ℕ} (large:max (2^65536) (max 2 (2^(minimum 3)))≤n):
    2^65536≤n ∧ 2≤n ∧ 2^(minimum 3)≤n:=by
  have inner: max 2 (2^(minimum 3)) ≤ n:=(Nat.le_max_right _ _).trans large
  exact ⟨(Nat.le_max_left _ _).trans large,(Nat.le_max_left _ _).trans inner,(Nat.le_max_right _ _).trans inner⟩

theorem all_inputs {f:Input→ℕ} (hf:SharpP f):
    ∃p:Input→Compiler.Input,∃h:Input→Host,Prints Fields.bits (fun x=>(Regular.Matrix.host (p x)).raw) ∧
      Prints Fields.bits (fun x=>PermissionRaw.source (job (p x))) ∧
      ∀x,(h x).val=job (p x) ∧ Regular.Matrix.admissible (Regular.Matrix.host (p x)) ∧
        restricted (h x).val ∧ (root (h x)).models=f x ∧ 2≤Chronological.dimension (job (p x)).d ∧
        Nat.card (OrdinaryPermissions.model (formula (job (p x))).F)=f x ∧
        ∀(k:ℕ)(live:Chronological.dimension (job (p x)).d=k+2)(i:Fin (k+2+1)),
          (PermissionRaw.reflected (job (p x)) k live).val.testBit i.val=(f x).testBit i.val:=by
  let lim:=max (2^65536) (max 2 (2^(minimum 3)))
  obtain ⟨p,graphBytes,copies,law⟩:=RegularRows.hard_graphs lim hf
  have raw:=RegularOwnSigns.at_own_order Fields.bits (fun x=>(Regular.Matrix.old (p x)).n)
    (fun x=>(Regular.Matrix.output (p x)).edge) graphBytes copies
  have bounds (x:Input):2^65536≤(job (p x)).d+1 ∧ 2≤(job (p x)).d+1 ∧ 2^(minimum 3)≤(job (p x)).d+1:=by
    have size: (job (p x)).d+1=(Regular.Matrix.host (p x)).graph.n:=rfl
    rw [size]
    exact required (law x).1
  have active (x:Input):minimum 3≤lam (formula (job (p x))):=
    linear_level (job (p x)) (minimum 3) (bounds x).2.1 (bounds x).2.2
  let h:Input→Host:=fun x=>onHost (job (p x)) (active x)
  refine ⟨p,h,graphBytes,raw,?_⟩
  intro x
  have good:=(law x).2.1
  have values:=(cycles (p x) good).trans (law x).2.2
  have complete_:(root (h x)).models=Nat.card (OrdinaryPermissions.model (formula (job (p x))).F):=Nat.card_eq_fintype_card.symm
  refine ⟨rfl,good,(identity (p x) good).2.2,complete_.trans values,Chronological.active _ (bounds x).1,values,?_⟩
  intro k live i
  have digits:=reflected_matrix (Regular.Matrix.output (p x)).edge good.2.1 k live i
  have eq_:(Nat.card (Supported (Regular.Matrix.output (p x)).edge))=f x:=(Nat.card_congr (selections _)).symm.trans (law x).2.2
  exact digits.trans (congrArg (fun n:ℕ=>n.testBit i.val) eq_)
#print axioms identity
#print axioms cycles
#print axioms all_inputs
end Paper7.OrdinaryMenuDiagonal.RegularImage
