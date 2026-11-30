import Paper7.OrdinaryMenuBoundaryDecoded
import Paper7.OrdinaryMenuExplicitClassPower
import Paper7.OrdinaryMenuVerifierMenuTables
import Paper7.OrdinaryMenuExplicitBoundaryQuery

/-! Use the positive-only packing's complete-probe interval on the actual
compact CNF and its four original coordinates. Reconstruction takes the
full preprinted list and works on every binary counting input. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive
open Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Boundary.Literal.Original
attribute [local irreducible] Prints Computes
variable {δ:ℕ} (three:3≤δ)
theorem exact_class (C e:ℕ) (co:0<C) (exp:0<e):∃K:Files.Word→Bool,
    (∀q:Address δ three,bounded C e (body three q)→K (query three q)=q.ask.answer) ∧ DigitClass K:=by
  obtain ⟨K,machine,right⟩:=one three C e
  have read (j:HardRoot δ):(batch three j.val).map K=answers three j.val:=by
    change (List.ofFn _).map K=List.ofFn _
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (fun i=>right (hit three ((shape three).atSerial ⟨j.val,i⟩))
      (covered co exp j.val.l.p j.property)))
  let s:=fun j:HardRoot δ=>pair j.val.raw ((batch three j.val).map K)
  have decoded:=((copy s).first.both ((copy s).second.congr read)).then_ ((recovered three).reindex (Subtype.val:HardRoot δ→RootJob δ))
  exact ⟨K,right,digit_class machine (from_issued three (batch three) (issued three) decoded)⟩

#print axioms exact_class
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive
