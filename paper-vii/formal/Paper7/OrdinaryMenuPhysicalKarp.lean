import Paper7.OrdinaryMenuPermissionMatrix
import Paper7.OrdinaryMenuLargeHamiltonian

/-! On every binary source input, the regular planar matrix reduction emits
a genuine active physical instance. The same total parity-counting language
also reads every order and every old sign array of the unrestricted menu. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
open DegreeThreeHamiltonian PermissionBridgeOrdinary GlobalParityHamiltonianHard
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form

abbrev RegularHost := {p:SharpMembership.Host//Regular.Matrix.admissible p}
private theorem original_edge (p:SharpMembership.Host) :
    GlobalParityPaddedFile.graph p.graph.cells=p.graph.edge:=by
  funext i j
  simp only [GlobalParityPaddedFile.graph,GlobalParityPaddedFile.addr,GraphFile.cells,Equiv.symm_apply_apply]

def ofRegular (p:RegularHost) : Graph :=
  ⟨p.val.graph.n,p.val.positive,p.val.graph.cells,fun v=>by rw [original_edge];exact p.property.2.1 v⟩

theorem faithful (p:RegularHost) : cycles (ofRegular p)=Nat.card p.val.Cycles:=by
  change Nat.card (Supported (GlobalParityPaddedFile.graph p.val.graph.cells))=_
  rw [original_edge]
  exact (Nat.card_congr (selections p.val.graph.edge)).symm

theorem square : Prints (fun p:RegularHost=>p.val.raw) (Fields.bits ∘ input ∘ ofRegular) := by
  apply (copy (fun p:RegularHost=>p.val.raw)).second.congr
  exact fun p=>table_ofFn p.val.graph.cells

def result (p:RegularHost) : Job := actual (ofRegular p)
theorem originals : Prints (fun p:RegularHost=>p.val.raw) (PermissionRaw.source∘result) :=
  (square.then_ (ordinary.reindex ofRegular)).congr (fun p=>congrArg Fields.bits (source (ofRegular p)).symm)

theorem complete : ∃F:Input→ℕ,SharpP F ∧
    (∀(j:Job)(k:ℕ)(a:Chronological.dimension j.d=k+2),
      (F j.x).testBit 0=Chronological.posted j.d k j.K a j.clock j.s) ∧
    ∀f:Input→ℕ,SharpP f→∃a:Input→RegularHost,Prints Fields.bits (fun x=>(a x).val.raw) ∧
      Prints Fields.bits (fun x=>PermissionRaw.source (result (a x))) ∧
      ∀x,let j:=result (a x)
        2≤Chronological.dimension j.d ∧ F j.x=f x ∧
          ∀(k:ℕ)(active:Chronological.dimension j.d=k+2)(i:Fin (k+2+1)),
            (reflected j k active).val.testBit i.val=(f x).testBit i.val := by
  obtain ⟨F,member,counts⟩:=PermissionRaw.count
  have shown (j:Job) (k:ℕ) (a:Chronological.dimension j.d=k+2):
      (F j.x).testBit 0=Chronological.posted j.d k j.K a j.clock j.s:=
    (congrArg (fun n:ℕ=>n.testBit 0) (counts j)).trans (CubeFiles.posted j.d j.K k j.clock j.s a)
  refine ⟨F,member,shown,?_⟩
  intro f good
  obtain ⟨host,raw,real⟩:=LargeHamiltonian.parsimonious (2^65536) good
  let a:=fun x:Input=>(⟨host x,(real x).2.1⟩:RegularHost)
  refine ⟨a,raw,raw.then_ (originals.reindex a),?_⟩
  intro x
  let p:=ofRegular (a x)
  have dim:2^65536≤(actual p).d+1:=by
    rw [order]
    exact (real x).1.trans (Nat.le_add_right _ _)
  have exact_:cycles p=f x:=(faithful (a x)).trans (real x).2.2
  exact ⟨Chronological.active _ dim,(counts (actual p)).trans ((exact_count p).trans exact_),
    fun k active i=>(posted_digits p k active i).trans (congrArg (fun n:ℕ=>n.testBit i.val) exact_)⟩

#print axioms faithful
#print axioms originals
#print axioms complete
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
