import Paper7.CircuitReductionPaddingRequest
import Paper7.CircuitReductionUniformFiles

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles
open CircuitEncoding ReductionLanguages CircuitLanguages.Relativized.Counter

def listed (P:LinearPresentation L) (x:Input):Input:=OrdinaryFile.listed (P.circuit x)
def needed (P:LinearPresentation L) (x:Input):ℕ:=WidthPadding.size P.coefficient x.1

theorem listed_file (P:LinearPresentation L):Printed (listed P):=by
  obtain ⟨K,d,run_⟩:=OrdinaryFile.normalized
  exact on_file P.generate OrdinaryFile.normalize OrdinaryFile.result K d (fun x=>(run_ (P.circuit x)).1)

theorem request_file (P:LinearPresentation L):Printed (fun x=>request (listed P x) (needed P x)):=by
  let paired:=fun x:Input=>Fields.word (Tagged.pairWord (Fields.bits (listed P x)) (Fields.bits x))
  let marked:=fun x:Input=>Fields.word (Fields.unary (needed P x)++Fields.bits (listed P x))
  have keep:Printed paired:=both (listed_file P)
  obtain ⟨D,a,f,K,e,mark,print_⟩:=WidthPadding.header_file P.coefficient
  have phase:Printed marked:=by
    apply on_file keep D a K e;intro x
    have val:f (paired x)=marked x:=by
      have h:=print_ (Fields.bits x) (Fields.bits (listed P x))
      simp only [Fields.bits,List.length_ofFn] at h;exact h
    rw [←val];exact mark (paired x)
  obtain ⟨E,j,A,i,render_⟩:=WidthPadding.formed
  apply on_file phase E j A i;intro x
  have real:=render_ (needed P x) (Fields.bits (listed P x));dsimp only at real
  rw [Fields.word_bits] at real;exact real

theorem represented (P:LinearPresentation L) (V:Verifier) (det:V.decider=ExplicitFile.checker false) (x:Input):
    (∃y:Fin (needed P x)→Bool,(instance_ V (listed P x) (needed P x)).eval y=true)↔L x:=by
  let c:=P.circuit x;let t:=OrdinaryFile.compressed c;let init:=P.width x
  have used:(OrdinaryFile.named c).length≤P.width x:=Relativized.CompactWords.dense_width (OrdinaryFile.embed c)
  have room:(OrdinaryFile.named c).length≤needed P x:=by
    have u:=P.narrow x;have m:P.coefficient*(x.1+1)≤(P.coefficient+2)*(x.1+1):=Nat.mul_le_mul_right _ (by omega)
    exact used.trans (u.trans m)
  let eq:=ExplicitFile.assignmentEquiv t (needed P x) room
  have sat:(∃y:Fin (needed P x)→Bool,Accepts V.decider (pair (listed P x) y))↔∃y:Fin (OrdinaryFile.named c).length→Bool,t.eval y=true:=by
    rw [det];constructor
    · rintro ⟨y,ok⟩;exact ⟨(eq.symm ⟨y,ok⟩).val,(eq.symm ⟨y,ok⟩).property⟩
    · rintro ⟨y,ok⟩;exact ⟨(eq ⟨y,ok⟩).val,(eq ⟨y,ok⟩).property⟩
  exact (exists_congr (truth V (listed P x) (needed P x))).trans (sat.trans ((OrdinaryFile.decision c).symm.trans (P.accepts x).symm))

theorem padded_listed (P:LinearPresentation L) (V:Verifier):Printed (fun x=>namedFile V (listed P x) (needed P x)):=by
  obtain ⟨D,a,K,d,make⟩:=compiled V
  obtain ⟨A,i,input_⟩:=length_bound (listed_file P)
  have poly:PolyBound (fun n=>K*(A*(n+1)^i+(P.coefficient+2)*(n+1)+2)^d):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨H,j,cap⟩:=poly
  apply after (request_file P) D a H j;intro x
  obtain ⟨t,lt,end_⟩:=(make (listed P x) (needed P x)).1
  refine ⟨t,lt.trans (le_trans ?_ (cap x.1)),end_⟩
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.add_le_add_right (input_ x) (needed P x)) 2

def paddedFile (P:LinearPresentation L) (V:Verifier) (x:Input):Input:=
  Fields.word (Code.write (instance_ V (listed P x) (needed P x)))

theorem padded_file (P:LinearPresentation L) (V:Verifier):Printed (paddedFile P V):=by
  apply on_file (padded_listed P V) ListedHeader.strip ListedHeader.stripped 8 1;intro x
  let z:=namedFile V (listed P x) (needed P x)
  obtain ⟨t,ht,done_⟩:=ListedHeader.tail_file (needed P x) (Code.write (instance_ V (listed P x) (needed P x)))
  refine ⟨t,?_,done_⟩;change t≤3*z.1+5 at ht;change t≤8*(z.1+1)^1;rw [pow_one];omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles.padded_file
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles.represented

