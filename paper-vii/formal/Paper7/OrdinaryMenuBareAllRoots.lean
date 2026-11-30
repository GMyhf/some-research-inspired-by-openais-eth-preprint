import Paper7.OrdinaryMenuBarePhysicalWords
import Paper7.OrdinaryMenuBareBatchRecovery
import Paper7.OrdinaryMenuSmallCount
import Paper7.OrdinaryMenuCountCases
import Paper7.OrdinaryMenuMatrixDecision

/-! On every raw permission file, issue the complete high-bit batch of its own active layout or no queries at a small root. At a small root count the assignments of the very same declared CNF directly. The resulting ordinary decoder yields the exact Hamiltonian cycle count for every represented loopless input matrix. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns.AllRoots
open NormalBarrier.QuotientRecovery LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages OrdinaryMenuDiagonal OrdinaryPermissions
open OrdinaryMenuDiagonal.PermissionRaw
open scoped Classical
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form
private abbrev three : 3≤3:=by decide

def Active (j:PermissionRaw.Job):Prop:=minimum 3≤lam (formula j)
instance (j:PermissionRaw.Job):Decidable (Active j):=inferInstanceAs (Decidable (_ ≤ _))

def questions (j:PermissionRaw.Job):List Files.Word:=if h:Active j then batch ⟨j,h⟩ else []

theorem flag:Flag PermissionRaw.source (fun j=>decide (Active j)):=by
  have number:=PermissionRaw.declared.then_ (clock_.reindex formula)
  have logs:0<Nat.clog 2 (3+1):=Nat.clog_pos (by decide) (by decide)
  have positive:0<minimum 3:=(Nat.mul_pos (by decide : 0<1000) logs).trans_le (Nat.le_max_right _ _)
  apply (Capped.totalize (lt_ (const PermissionRaw.source (minimum 3-1)) number.computes)).congr
  intro j
  apply congrArg (fun v:Bool=>[v])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Active]
  omega

theorem listed_all:Prints PermissionRaw.source (fun j=>FoldFiles.frames (questions j)):=by
  let included:=fun a:Host=>FoldFiles.frames (batch a)
  let omitted:=fun _: {j:PermissionRaw.Job//¬Active j}=>FoldFiles.frames []
  apply (CountCases.cases_ PermissionRaw.source Active included omitted flag listed (constant _ _)).congr
  intro j
  by_cases h:Active j <;> simp only [questions,h,dif_pos,dif_neg,not_false_eq_true,included,omitted]

private abbrev Little:={j:PermissionRaw.Job//¬Active j}
private def exactSmall (j:Little):SmallCount.Small (2^(minimum 3)):=by
  let p:=formula j.val
  have cap:lam p≤minimum 3:=Nat.le_of_lt (Nat.lt_of_not_ge j.property)
  have fits:p.n≤64*PermissionUniversalSchedule.input (s0 p) (length_ p):=by
    unfold s0 PermissionUniversalSchedule.input
    omega
  exact ⟨p,(fits.trans (PermissionUniversalSchedule.sizes (s0 p) (length_ p)).2.1).trans
    (Nat.pow_le_pow_right (by decide:0<2) cap)⟩

def exactCount (j:PermissionRaw.Job):ℕ:=Nat.card (model (formula j).F)
def answered (T:Files.Word→Bool) (j:PermissionRaw.Job):Files.Word:=pair (PermissionRaw.source j) ((questions j).map T)

theorem recovered_all {T:Files.Word→Bool} (same:∀q:Query,T (address_ q)=answer q):
    Prints (answered T) (fun j=>Fields.natField (exactCount j)):=by
  let out:=fun j:PermissionRaw.Job=>Fields.natField (exactCount j)
  let active:=fun a:Host=>out a.val
  let inactive:=fun a:Little=>out a.val
  have hi:Prints (answered T∘Subtype.val) active:=by
    let s:=answered T∘(Subtype.val:Host→PermissionRaw.Job)
    have input_:Prints s (RootJob.raw∘root):=(copy s).first.then_ declared
    have bits:Prints s (RootJob.answers three∘root):=(copy s).second.congr (fun a=>by
      change (questions a.val).map T=RootJob.answers three (root a)
      rw [questions,dif_pos (show Active a.val from a.property)]
      exact replies same a)
    exact ((input_.both bits).then_ ((recovered three).reindex root)).congr
      (fun a=>congrArg Fields.natField (show (root a).models=exactCount a.val from Nat.card_eq_fintype_card.symm))
  have lo:Prints (answered T∘Subtype.val) inactive:=by
    let s:=answered T∘(Subtype.val:Little→PermissionRaw.Job)
    have input_:Prints s (SmallCount.src∘exactSmall):=
      (copy s).first.then_ (PermissionRaw.declared.reindex Subtype.val)
    exact (input_.then_ ((SmallCount.ordinary _).reindex exactSmall)).congr
      (fun a=>congrArg Fields.natField (show SmallCount.models (exactSmall a).val=exactCount a.val from Nat.card_eq_fintype_card.symm))
  apply (CountCases.cases_ (answered T) Active active inactive ((copy (answered T)).first.then_ flag) hi lo).congr
  intro j
  split <;> rfl

attribute [local irreducible] Matrix.actual Matrix.input Matrix.cycles PermissionRaw.source questions FoldFiles.frames

theorem matrix_counts:∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧
    LiteralFiles.OriginalAllSizes.BareAt T ∧
    Prints (Fields.bits∘Matrix.input) (fun p=>FoldFiles.frames (questions (Matrix.actual p))) ∧
    Prints (fun p=>pair (Fields.bits (Matrix.input p)) ((questions (Matrix.actual p)).map T))
      (fun p=>Fields.natField (Matrix.cycles p)):=by
  obtain ⟨T,upper,small,read⟩:=Original.one_all
  have asks:=listed_all.reindex (Matrix.actual : Matrix.Graph→PermissionRaw.Job)
  have emitted:=Matrix.emitted.then_ asks
  have asks_eq:(fun j:PermissionRaw.Job=>FoldFiles.frames (questions j))∘Matrix.actual=
      (fun p=>FoldFiles.frames (questions (Matrix.actual p))):=rfl
  rw [asks_eq] at emitted
  refine ⟨T,upper,LiteralFiles.OriginalAllSizes.bare_at small read,emitted,?_⟩
  let s:=fun p=>pair (Fields.bits (Matrix.input p)) ((questions (Matrix.actual p)).map T)
  have header:Prints s (PermissionRaw.source∘Matrix.actual):=(copy s).first.then_ Matrix.emitted
  exact ((header.both (copy s).second).then_ ((recovered_all read).reindex Matrix.actual)).congr
    (fun p=>congrArg Fields.natField (Matrix.exact_count p))

#print axioms listed_all
#print axioms recovered_all
#print axioms matrix_counts
end Paper7.OrdinaryMenuPublic.FixedSigns.AllRoots
