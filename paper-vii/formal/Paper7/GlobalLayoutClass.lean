import Paper7.GlobalLayoutCompleteFile
import Paper7.GlobalLayoutOneCall
import Paper7.GlobalParityMomentPrepare
import Paper7.WordClassCountOutputs

/-! Every legal answer on the original ordinary signs has one canonical
count output. Selection may use any computation internal to the same
call. Length advice is physically packed once for every reachable query
length. -/
noncomputable section
namespace Paper7.GlobalLayout.Class
open NativeOrder NativeDfsControl.Files NativeValueOracle NativeNetwork SourceFormula GlobalParityOriginalPermissionFile
open PermissionRightDeclaredFile DefinitionalCNF TruncatedProbeMenu WordClass.Advice
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial Classical

structure Answer (I:Instance) where
  f:Base[X]
  hm:f.Monic
  n:ℕ
  deg:f.natDegree=n+1
  ir:Irreducible (f.map PermissionCoordinateUnramified.red)
  ell:ℕ
  hl:0<ell
  names:ℕ
  row:Nodes (core I)→Fin names
  col:CNFCloning.Position (core I)→Fin names
  H:ℕ
  p:ℕ
  z:Relation.Reply (Coeff f ell) (OneCall.hostNet (B:=Coeff f ell) (core I) row col H) p
  good:Relation.Legal (numericOrder hm (by rw [deg];omega) ell) p z
  room:Nat.card {x//Holds I.f x}<2^(p+1)

def Answer.data {I:Instance} (q:Answer I):Words.Instance:=
  ⟨q.f,q.hm,q.n,q.deg,q.ir,q.ell,q.hl,_,q.p,q.z⟩
def source (I:Instance):=Fields.bits (physical I)
abbrev Choose:=(I:Instance)→Answer I
def reply (s:Choose) (I:Instance):=CompleteFile.file (s I).data
def models (I:Instance):=Nat.card {x//Holds I.f x}
def target (I:Instance):=Fields.natField (models I)

theorem decoder (s:Choose):Prints (reply s) target:=by
  let w:=fun I:Instance=>(s I).p+1
  have fixed:Prints (reply s) (fun I=>List.ofFn (digits (w I) (models I))):=by
    apply (CompleteFile.postprocess.reindex (fun I=>(s I).data)).congr;intro I
    have h:contraction (s I).data.N=(models I:Coeff (s I).f (s I).ell):=by
      rw [show (s I).data.N=OneCall.hostNet (core I) (s I).row (s I).col (s I).H from rfl,OneCall.host_count,counted];rfl
    rw [Function.comp_apply,CompleteFile.original (s I).data (s I).good (models I) h,NativeBinary.encode_cast,NativeBinary.low_digits];rfl
  exact fixed.then_ (canonical w models (fun _=>Nat.succ_pos _) (fun I=>(s I).room))

theorem print_request (V:Verifier) (c d:ℕ) (hc:0<c):Prints Fields.bits (source∘OneCall.request V c d hc):=
  Capped.totalize (GlobalParityMoment.costed id (OneCall.address V c d hc) (OneCall.forms V c d hc))

theorem uniform (solver:Prints source target):CountsInFP:=by
  rintro F ⟨V,c,d,same⟩
  by_cases pos:0<c
  · apply ((print_request V c d pos).then_ (solver.reindex (OneCall.request V c d pos))).congr
    intro x;exact congrArg Fields.natField ((OneCall.witness V c d pos x).trans (same x).symm)
  · have hc:c=0:=by omega
    subst c;exact (CNFRoot.zero_fp V d).congr (fun x=>congrArg Fields.natField (same x).symm)

theorem one_solver (s:Choose) (solver:Prints source (reply s)):CountsInFP:=uniform (solver.then_ (decoder s))

theorem numeric_records {records:Instance→List Bool} (s:Choose) (solver:Prints source records)
    (paid:Prints records (reply s)):CountsInFP:=one_solver s (solver.then_ paid)

theorem single_advice (s:Choose) (solver:Advised source (reply s)):counts_in_FPadvice:=by
  have m:=post solver (decoder s)
  rintro F ⟨V,c,d,same⟩
  by_cases pos:0<c
  · apply WordClass.Advice.congr (pre (print_request V c d pos) (WordClass.Advice.reindex m (OneCall.request V c d pos)))
    intro x;exact congrArg Fields.natField ((OneCall.witness V c d pos x).trans (same x).symm)
  · have hc:c=0:=by omega
    subst c;exact WordClass.Advice.congr (plain (CNFRoot.zero_fp V d)) (fun x=>congrArg Fields.natField (same x).symm)

end Paper7.GlobalLayout.Class
#print axioms Paper7.GlobalLayout.Class.one_solver
#print axioms Paper7.GlobalLayout.Class.numeric_records
#print axioms Paper7.GlobalLayout.Class.single_advice
