import Paper7.GlobalLayoutMultivalued

/-! Exactly one multivalued call, with a byte transducer for its request
and a byte transducer correct on every legal reply. Even a zero-width
verifier may issue one ordinary call and then evaluate its sole witness. -/
noncomputable section
namespace Paper7.GlobalLayout.OneOrdinaryCall
open CNFPorts SignedSource Multivalued NativeDfsControl NativeDfsControl.Files NativeValueOracle
open PermissionRightDeclaredFile CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordClass.Advice
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw PermissionDiagonalOrder.total
attribute [local irreducible] Prints Computes

def instance_ (I:Instance):Job:=Classical.choose (embedded I)
theorem chosen (I:Instance):(instance_ I).x=GlobalParityOriginalPermissionFile.physical I ∧ count_ (instance_ I)=Class.models I:=
  Classical.choose_spec (embedded I)
def query (V:Verifier) (c d:ℕ) (pos:0<c) (x:Input):Job:=instance_ (OneCall.request V c d pos x)
theorem source (V:Verifier) (c d:ℕ) (pos:0<c):Prints Fields.bits (SignedSource.source∘query V c d pos):=
  (Class.print_request V c d pos).congr (fun x=>congrArg Fields.bits (chosen (OneCall.request V c d pos x)).1.symm)
theorem count (V:Verifier) (c d:ℕ) (pos:0<c) (x:Input):count_ (query V c d pos x)=paths V c d x:=
  (chosen _).2.trans (OneCall.witness V c d pos x)

def Single (F:Input→ℕ):Prop:=∃q:Input→Job,Prints Fields.bits (SignedSource.source∘q) ∧
  ∀a:Input→Record,(∀x,subject (a x)=q x)→
    Prints (fun x=>pair (Fields.bits x) (file (a x))) (fun x=>Fields.natField (F x))
theorem original {F:Input→ℕ} (verified:SharpP F):Single F:=by
  obtain ⟨V,c,d,agrees⟩:=verified
  by_cases pos:0<c
  · let q:=query V c d pos
    refine ⟨q,source V c d pos,?_⟩
    intro a ok
    let s:=fun x=>pair (Fields.bits x) (file (a x))
    have packet:Prints s (raw∘a):=by
      apply (((copy s).first.then_ (source V c d pos)).both (copy s).second).congr
      intro x;exact congrArg (fun j=>pair (SignedSource.source j) (file (a x))) (ok x).symm
    apply (packet.then_ (decoder.reindex a)).congr
    intro x;exact congrArg Fields.natField ((congrArg count_ (ok x)).trans ((count V c d pos x).trans (agrees x).symm))
  · have z:c=0:=by omega
    subst c;refine ⟨query V 1 d (by decide),source V 1 d (by decide),?_⟩
    intro a _;apply ((copy _).first.then_ (CNFRoot.zero_fp V d)).congr
    intro x;exact congrArg Fields.natField (agrees x).symm

theorem advice_class (a:Job→Record) (valid:∀j,subject (a j)=j) (solves:Advised SignedSource.source (file∘a)):
    counts_in_FPadvice:=by
  have m:=Multivalued.advice a valid solves
  rintro F ⟨V,c,d,agrees⟩
  by_cases pos:0<c
  · apply WordClass.Advice.congr (pre (source V c d pos) (WordClass.Advice.reindex m (query V c d pos)))
    intro x;exact congrArg Fields.natField ((count V c d pos x).trans (agrees x).symm)
  · have z:c=0:=by omega
    subst c;apply WordClass.Advice.congr (plain (CNFRoot.zero_fp V d))
    intro x;exact congrArg Fields.natField (agrees x).symm
end Paper7.GlobalLayout.OneOrdinaryCall
#print axioms Paper7.GlobalLayout.OneOrdinaryCall.original
#print axioms Paper7.GlobalLayout.OneOrdinaryCall.advice_class
