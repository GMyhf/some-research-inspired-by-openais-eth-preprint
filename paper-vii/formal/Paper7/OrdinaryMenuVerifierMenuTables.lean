import Paper7.OrdinaryMenuVerifierMenuRoots
import Paper7.OrdinaryMenuCountCases

/-! Print the entire table of physical questions from the gate-cloned
verifier CNF before querying any bit. Decode its replies on every input. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
open NormalBarrier.QuotientRecovery
open Layout Layout.RootJob NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

abbrev HardRoot (δ:ℕ) := {j:RootJob δ//j.l.p.n≤(CNFPad.raw j.l.p).length}

theorem from_issued {δ:ℕ} (three:3≤δ) {L:Files.Word→Bool} (qs:RootJob δ→List Files.Word)
    (issued:Prints RootJob.raw (fun j=>FoldFiles.frames (qs j)))
    (post:Prints (fun j:HardRoot δ=>pair j.val.raw ((qs j.val).map L)) (fun j=>Fields.natField j.val.models))
    (F:Input→ℕ) (sharp:SharpP F) : CountCases.TableReduction L F := by
  obtain ⟨V,c,d,ok⟩:=sharp
  by_cases live:0<c
  · let target:=fun x:Input=>(⟨VerifierMenu.root δ three V c d live x,VerifierMenu.declared δ three V c d live x⟩:HardRoot δ)
    let questions:=fun x:Input=>qs (target x).val
    have raw:Prints Fields.bits (fun x=>(target x).val.raw):=VerifierMenu.printed δ three V c d live
    refine ⟨questions,raw.then_ (issued.reindex (fun x=>(target x).val)),?_⟩
    let s:=fun x=>pair (Fields.bits x) ((questions x).map L)
    apply ((((copy s).first.then_ raw).both (copy s).second).then_ (post.reindex target)).congr
    intro x
    exact congrArg Fields.natField ((VerifierMenu.value δ three V c d live x).trans (ok x).symm)
  · have zero:c=0:=by omega
    subst c
    refine ⟨fun _=>[],constant Fields.bits [],?_⟩
    exact ((copy _).first.then_ (CNFRoot.zero_fp V d)).congr (fun x=>congrArg Fields.natField (ok x).symm)

#print axioms from_issued
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
