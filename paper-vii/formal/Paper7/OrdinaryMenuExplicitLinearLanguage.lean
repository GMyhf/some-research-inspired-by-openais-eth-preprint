import Paper7.OrdinaryMenuRootRecovery
import Paper7.OrdinaryMenuExplicitClassPower
import Paper7.OrdinaryMenuVerifierMenuTables
import Paper7.OrdinaryMenuExplicitLinearQuery

/-! On compact raw CNFs of the declared polynomial scale, the linear
packing's actual high-bit questions have one #P upper bound and recover
every #P count by one nonadaptive list of physical addresses. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Linear
open Layout Layout.RootJob NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
variable {δ:ℕ} (three:3≤δ)
theorem exact_class (C e:ℕ) (co:0<C) (exp:0<e):∃K:Files.Word→Bool,
    (∀q:Group (δ:=δ) three,bounded C e (body three q)→K (query three q)=(hit three q).answer) ∧ DigitClass K:=by
  obtain ⟨K,machine,right⟩:=one three C e
  have read (j:HardRoot δ):(batch three j.val).map K=answers three j.val:=by
    rw [batch,answers,List.map_ofFn]
    exact congrArg List.ofFn (funext (fun i=>right (blockOf three ⟨j.val,i⟩) (covered co exp j.val.l.p j.property)))
  let s:=fun j:HardRoot δ=>pair j.val.raw ((batch three j.val).map K)
  have decoded:=((copy s).first.both ((copy s).second.congr read)).then_ ((recovered three).reindex (Subtype.val:HardRoot δ→RootJob δ))
  exact ⟨K,right,digit_class machine (from_issued three (batch three) (issued three) decoded)⟩

#print axioms exact_class
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Linear
