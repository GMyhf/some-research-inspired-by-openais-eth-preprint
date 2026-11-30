import Paper7.OrdinaryMenuBareBatchRecovery
import Paper7.OrdinaryMenuPermissionLinearOrder
import Paper7.OrdinaryMenuPhysicalKarp
import Paper7.OrdinaryMenuRootRecovery
import Paper7.OrdinaryMenuRootModulus
import Paper7.OrdinaryMenuCountCases

/-! A fixed permission topology at every public order, now using the bare
signed input itself. All #P inputs produce an active restricted-sign host
through the parsimonious planar cubic matrix construction. All eligible
high-bit queries are paid before any replies and have the original bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NormalBarrier.QuotientRecovery
open LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical PermissionModulusSchedule NativePublicNumbers
open OrdinaryMenuDiagonal OrdinaryMenuDiagonal.PermissionRaw
open OrdinaryPermissions CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form

theorem physical (F:Input→ℕ) (sharp:SharpP F):
    ∃a:Input→Matrix.RegularHost,∃j:Input→Host,(∀x,(j x).val=Matrix.result (a x)) ∧
      Prints Fields.bits (fun x=>(a x).val.raw) ∧ Prints Fields.bits (fun x=>file (j x)) ∧
      ∀x,restricted (j x).val ∧ (root (j x)).models=F x:=by
  let m:=max 2 (2^(minimum 3))
  obtain ⟨raw,made,law⟩:=LargeHamiltonian.parsimonious m sharp
  let a:=fun x:Input=>(⟨raw x,(law x).2.1⟩:Matrix.RegularHost)
  let g:=fun x:Input=>Matrix.ofRegular (a x)
  have live (x:Input):minimum 3≤lam (formula (Matrix.actual (g x))):=
    Matrix.graph_level (g x) (minimum 3) ((Nat.le_max_left _ _).trans (law x).1) ((Nat.le_max_right _ _).trans (law x).1)
  let j:=fun x:Input=>(⟨Matrix.result (a x),live x⟩:Host)
  refine ⟨a,j,fun _=>rfl,made,made.then_ (Matrix.originals.reindex a),?_⟩
  intro x
  have fixed_:=Matrix.fixed_ports (g x)
  refine ⟨⟨fixed_.1,fun e i pos=>(fixed_.2 e i).trans (if_neg (Nat.ne_of_gt pos))⟩,?_⟩
  have counted:(root (j x)).models=Nat.card (model (formula (Matrix.actual (g x))).F):=Nat.card_eq_fintype_card.symm
  exact counted.trans ((Matrix.exact_count (g x)).trans ((Matrix.faithful (a x)).trans (law x).2.2))

theorem complete_batch (F:Input→ℕ) (sharp:SharpP F):
    ∃a:Input→Matrix.RegularHost,∃j:Input→Host,(∀x,(j x).val=Matrix.result (a x) ∧ restricted (j x).val ∧ (root (j x)).models=F x) ∧
      Prints Fields.bits (fun x=>(a x).val.raw) ∧ Prints Fields.bits (fun x=>FoldFiles.frames (batch (j x))) ∧
      ∀K:Files.Word→Bool,Correct K→Prints (fun x=>pair (Fields.bits x) ((batch (j x)).map K)) (fun x=>Fields.natField (F x)):=by
  obtain ⟨a,j,actual,printed,signs,values⟩:=physical F sharp
  refine ⟨a,j,fun x=>⟨actual x,values x⟩,printed,signs.then_ (listed.reindex j),?_⟩
  intro K good
  let s:=fun x=>pair (Fields.bits x) ((batch (j x)).map K)
  let physical_:=fun x:Input=>(⟨j x,(values x).1⟩:RestrictedHost)
  have files:=((copy s).first.then_ signs).both (copy s).second
  exact (files.then_ ((restricted_file good).reindex physical_)).congr
    (fun x=>congrArg Fields.natField (values x).2)

theorem all_counts {K:Files.Word→Bool} (ok:Correct K) (F:Input→ℕ) (sharp:SharpP F):CountCases.TableReduction K F:=by
  obtain ⟨_,j,_,_,made,decoded⟩:=complete_batch F sharp
  exact ⟨batch∘j,made,decoded K ok⟩

#print axioms physical
#print axioms original_count
#print axioms complete_batch
#print axioms original_bound
end Paper7.OrdinaryMenuPublic.FixedSigns
