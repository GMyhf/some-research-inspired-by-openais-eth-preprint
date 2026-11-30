import Paper7.OrdinaryMenuDiagonalPrintedProbe
import Paper7.OrdinaryMenuDiagonalActiveParity

/-! A single Boolean language on matrix words, at the fixed reflected
point, probe ordinal zero, constant coefficient and digit zero. Every
binary input is reduced to an active physical output of the source. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Language
open NativeNetwork NativeMesh DefinitionalCNF CNFCloning OrdinaryPermissions
open DegreeThreeHamiltonian DegreeThreeHamiltonian.SharpMembership NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages OrdinaryMenuDiagonal.Literal
open scoped Classical
private def low {X:Type} [Fintype X] (H:Geometry X) (G:CNF X) (h:incidences H.shape=incidences G):Bool:=
  (H.postedWord G h (Fintype.card X+H.units)).val.testBit 0
namespace Instance
def bit (p:Instance) (k:ℕ) (h:p.dimension=k+2):Bool:=
  low (p.named k h) p.actual p.incidence
theorem bit_value (p:Instance) (k:ℕ) (h:p.dimension=k+2):p.bit k h=(Nat.card p.host.Cycles).testBit 0:=
  ((p.named k h).postedBit p.actual p.incidence).trans (congrArg (fun n:ℕ=>n.testBit 0) p.exact_formula)
theorem unique_decision (p:Instance) (k:ℕ) (h:p.dimension=k+2) (at_most:Nat.card p.host.Cycles≤1):
    p.bit k h=true ↔ Nonempty p.host.Cycles:=by
  letI : Finite p.host.Cycles := Finite.of_equiv _ p.host.selectedCycle
  rw [bit_value]
  constructor
  · intro yes
    by_cases zero:Nat.card p.host.Cycles=0
    · simp [zero] at yes
    · exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero zero)).1
  · intro e
    have pos:0<Nat.card p.host.Cycles:=Nat.card_pos_iff.mpr ⟨e,inferInstance⟩
    rw [show Nat.card p.host.Cycles=1 by omega]
    decide
end Instance
theorem bit_complete:∃L:Input→Bool,
    (∃F:Input→ℕ,SharpP F ∧ ∀x,L x=(F x).testBit 0) ∧
    (∀(p:Instance)(k:ℕ)(h:p.dimension=k+2),L (Fields.word p.host.raw)=p.bit k h) ∧
    ∀f:Input→ℕ,SharpP f→∃p:Input→Instance,Prints Fields.bits (fun x=>(p x).host.raw) ∧
      ∀x,Regular.Matrix.admissible (p x).host ∧
        ∃h:2≤(p x).dimension,(p x).bit ((p x).dimension-2) (by omega)=(f x).testBit 0:=by
  obtain ⟨F,member,eval_,hard⟩:=active_complete
  refine ⟨fun x=>(F x).testBit 0,⟨F,member,fun _=>rfl⟩,?_,?_⟩
  · intro p k h
    exact (congrArg (fun n:ℕ=>n.testBit 0) (eval_ p)).trans (p.bit_value k h).symm
  · intro f hf
    obtain ⟨p,file,rep⟩:=hard f hf
    refine ⟨p,file,?_⟩
    intro x
    obtain ⟨good,val_,on_,_⟩:=rep x
    exact ⟨good,on_,((p x).bit_value _ _).trans (congrArg (fun n:ℕ=>n.testBit 0) ((eval_ _).symm.trans val_))⟩
end Paper7.OrdinaryMenuDiagonal.Language
#print axioms Paper7.OrdinaryMenuDiagonal.Language.Instance.bit_value
#print axioms Paper7.OrdinaryMenuDiagonal.Language.Instance.unique_decision
#print axioms Paper7.OrdinaryMenuDiagonal.Language.bit_complete
