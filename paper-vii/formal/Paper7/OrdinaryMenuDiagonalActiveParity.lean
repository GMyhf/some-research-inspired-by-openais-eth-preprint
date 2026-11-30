import Paper7.OrdinaryMenuLargeHamiltonian
import Paper7.OrdinaryMenuDiagonalLiteralPermission
import Paper7.OrdinaryMenuDiagonalPostedWindow

/-! Parity hardness with a genuine designated child on every reduction
output. All emitted graph files are planar, loopless and three-regular,
and the reduction preserves the full count before taking its parity. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Language
open NativeNetwork NativeMesh NativePackets NativeShadow DefinitionalCNF CNFCloning OrdinaryPermissions
open PermanentEncoding HCSwitch SourceFormula ModeLabels OrdinaryMenuPublic OrdinaryMenuDiagonal.Literal
open DegreeThreeHamiltonian DegreeThreeHamiltonian.SharpMembership NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages GlobalParityHamiltonianPermission
open scoped Classical
namespace Instance

theorem enough_ports (p:Instance) (large:2≤p.host.graph.n):p.host.graph.n≤Fintype.card (Position p.shell):=by
  let n:=p.host.graph.n
  let sign_:=bits (fun _:Edge (loopless n)=>true) (fun (e:Edge (loopless n)) (i:Fin p.K)=>
    if i=p.representative then gate (fun _ _=>false) e else true)
  have low:PhysicalCells.P (N:=n) (K:=p.K)≤Fintype.card (Position p.shell):=
    Fintype.card_le_of_injective _ (PhysicalCells.inPos p.host.root sign_).injective
  rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension] at low
  have pred:0<n-1:=by change 2≤n at large;omega
  exact (Nat.le_mul_of_pos_right n pred).trans ((Nat.le_mul_of_pos_right _ (PrintedWidths.positive_copies n)).trans low)

theorem enough_dimension (p:Instance) (large:2≤p.host.graph.n) (r:ℕ) (level:65536≤r) (many:2^r≤p.host.graph.n):
    2≤p.dimension:=by
  let s:=p.size_
  let h:=Fintype.card (Position p.shell)
  have lo:2^r≤h:=many.trans (p.enough_ports large)
  have volume:2^r≤64*Schedule.input s h:=by unfold Schedule.input;omega
  have log_:=Nat.clog_mono_right 2 volume
  rw [Nat.clog_pow _ _ (by decide:1<2)] at log_
  change 2≤2*((2*Nat.clog 2 (64*Schedule.input s h))/131072)
  omega

theorem posted (p:Instance) (k:ℕ) (active:p.dimension=k+2)
    {R S L:Type} [CommRing R] [CommRing S] [CommRing L] [Algebra ℚ L] [Algebra TruncatedProbeMenu.Base R]
    (nodes:Points (k+2) (p.named k active).depth_→Fin ((p.named k active).mass_*(2^(k+2+1)-1)+1)→S)
    (sep:∀t,NativeProbes.Separated (nodes t)) (D:NativeShadow.Order S R L) {I:Type} [Fintype I]
    (basis:Module.Basis I TruncatedProbeMenu.Base R) (q:ℕ) (j:Fin ((p.named k active).mass_*(2^(k+2+1)-1)+1)):
    (p.named k active).readLow p.actual p.incidence nodes sep D basis q j (γ k 0) 1 (Nat.succ_le_succ (Nat.zero_le _))=
      (Nat.card p.host.Cycles:NativeWords.Word R 1):=by
  rw [(p.named k active).low_parity p.actual p.incidence nodes sep D basis q j,if_pos rfl,p.exact_formula]
theorem unique_or_zero (p:Instance) (k:ℕ) (active:p.dimension=k+2) (z:F₂)
    (unique_:Nat.card p.host.Cycles≤1):p.literalChild k active z=1 ↔ Nonempty p.host.Cycles:=by
  letI : Finite p.host.Cycles := Finite.of_equiv _ p.host.selectedCycle
  rw [p.literal_parity k active z]
  constructor
  · intro yes
    by_cases zero:Nat.card p.host.Cycles=0
    · rw [zero,Nat.cast_zero] at yes
      exact (zero_ne_one yes).elim
    · exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero zero)).1
  · intro present
    have pos:0<Nat.card p.host.Cycles:=Nat.card_pos_iff.mpr ⟨present,inferInstance⟩
    rw [show Nat.card p.host.Cycles=1 by omega,Nat.cast_one]
end Instance

theorem active_complete:∃F:Input→ℕ,SharpP F ∧ (∀p:Instance,F (Fields.word p.host.raw)=Nat.card p.host.Cycles) ∧
    ∀f:Input→ℕ,SharpP f→∃p:Input→Instance,Prints Fields.bits (fun x=>(p x).host.raw) ∧
      ∀x,Regular.Matrix.admissible (p x).host ∧ F (Fields.word (p x).host.raw)=f x ∧
        ∃active:2≤(p x).dimension,∀z:F₂,(p x).literalChild ((p x).dimension-2) (by omega) z=(f x:F₂):=by
  obtain ⟨F,member,evaluates⟩:=SharpMembership.original
  refine ⟨F,member,fun p=>evaluates p.host,?_⟩
  intro f hf
  obtain ⟨a,file,hard⟩:=LargeHamiltonian.parsimonious (2^65536) hf
  let p:=fun x:Input=>(⟨a x,(hard x).2.1.2.1⟩:Instance)
  refine ⟨p,file,?_⟩
  intro x
  have large:2≤(p x).host.graph.n:=by have:= (hard x).2.1.1;change 2≤(a x).graph.n;omega
  have on_:=Instance.enough_dimension (p x) large 65536 (Nat.le_refl _) (hard x).1
  refine ⟨(hard x).2.1,(evaluates (a x)).trans (hard x).2.2,on_,?_⟩
  intro z
  exact ((p x).literal_parity _ _ z).trans (congrArg (fun n:ℕ=>(n:F₂)) (hard x).2.2)
end Paper7.OrdinaryMenuDiagonal.Language
#print axioms Paper7.OrdinaryMenuDiagonal.Language.Instance.enough_dimension
#print axioms Paper7.OrdinaryMenuDiagonal.Language.Instance.posted
#print axioms Paper7.OrdinaryMenuDiagonal.Language.Instance.unique_or_zero
#print axioms Paper7.OrdinaryMenuDiagonal.Language.active_complete
