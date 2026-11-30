import Paper7.NormalBarrierSparseWalshCITapeSortStage
import Paper7.NormalBarrierQuotientParallelFiles

/-! Duplicate the actual large input, run two ordinary stages on its
two tapes, and concatenate the returned streams in linear time. Both
children may retain or transform records for the next sparse round. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages QuotientRecovery

theorem reindex {α β:Type} {s x y:α→Word} (p:Stage s x y) (f:β→α):Stage (s∘f) (x∘f) (y∘f):=by
  obtain ⟨D,o,A,e,run⟩:=p;exact ⟨D,o,A,e,fun z=>run (f z)⟩
theorem same {α:Type} (s x:α→Word):Stage s x x:=by
  obtain ⟨D,o,A,f⟩:=FixedPrefix.run []
  exact ⟨D,o,A,0,fun p=>by simpa only [List.nil_append,pow_zero,Nat.mul_one] using f (x p)⟩

theorem both {α:Type} {s x y z:α→Word} (a:Stage s x y) (b:Stage s x z):
    Stage s x (fun p=>Files.pair (y p) (z p)) := by
  obtain ⟨D,o,A,e,f⟩:=a;obtain ⟨V,i,B,j,g⟩:=b
  let fee:=fun n:ℕ=>24+6*(A*(n+1)^e)+3*(B*(n+1)^j)
  have poly:PolyBound fee:=by dsimp only [fee];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨ParallelFiles.device D o V i,ParallelFiles.port D o V i,K,k,?_⟩;intro p
  obtain ⟨t,pt,st⟩:=f p;obtain ⟨u,pu,su⟩:=g p
  obtain ⟨v,pv,sv⟩:=ParallelFiles.both D o V i _ _ _ _ _ _ _ st su
  rw [Fields.bits_word,Fields.bits_word] at sv
  have ylen:=Preparation.Decoder.size (show Preparation.Decoder.At D o (Fields.word (x p)) (Fields.word (y p)) t from ⟨t,le_rfl,st.1,st.2.1,st.2.2.1⟩)
  have zlen:=Preparation.Decoder.size (show Preparation.Decoder.At V i (Fields.word (x p)) (Fields.word (z p)) u from ⟨u,le_rfl,su.1,su.2.1,su.2.2.1⟩)
  let m:=(x p).length;let n:=(s p).length;let l:=A*(n+1)^e;let r:=B*(n+1)^j
  change (y p).length≤m+t at ylen;change (z p).length≤m+u at zlen
  change v≤3*m+8+t+u+(5*(y p).length+2*(z p).length+6) at pv
  change t≤(m+1)*l at pt;change u≤(m+1)*r at pu
  refine ⟨v,le_trans ?_ (Nat.mul_le_mul_left (m+1) (rate n)),TapeSort.clock sv⟩
  change v≤(m+1)*(24+6*l+3*r)
  rw [show (m+1)*(24+6*l+3*r)=24*(m+1)+6*((m+1)*l)+3*((m+1)*r) by ring];omega

def dropLength:FinitePass.Spec Bool:=⟨false,fun s=>if s then [true] else [],rfl,
  fun s b=>if s then (true,some b) else (!b,none),fun _=>none⟩
theorem writing (ys:Word):FinitePass.scan dropLength true ys=(true,ys):=by
  induction ys with
  | nil=>rfl
  | cons b bs ih=>change ((FinitePass.scan dropLength true bs).1,b::(FinitePass.scan dropLength true bs).2)=_;rw [ih]
theorem counted (n:ℕ) (ys:Word):FinitePass.scan dropLength false (tally n++false::ys)=(true,ys):=by
  induction n with
  | zero=>change FinitePass.scan dropLength true ys=_;exact writing ys
  | succ n ih=>change FinitePass.scan dropLength false (true::(tally n++false::ys))=_;simpa only [FinitePass.scan,dropLength,Bool.false_eq_true,if_false,Bool.not_true,Option.toList_none,List.nil_append] using ih
theorem joined {α:Type} (s y z:α→Word):Stage s (fun p=>Files.pair (y p) (z p)) (fun p=>y p++z p) := by
  have inj:Function.Injective dropLength.code:=by intro a b h;cases a <;>cases b <;>simp_all [dropLength]
  obtain ⟨D,o,A,f⟩:=FinitePass.physical dropLength inj
  refine ⟨D,o,A,0,?_⟩;intro p
  obtain ⟨v,pv,r⟩:=f (Files.pair (y p) (z p))
  have eq_:FinitePass.result dropLength (Files.pair (y p) (z p))=y p++z p:=by
    have form:Files.pair (y p) (z p)=tally (y p).length++false::(y p++z p):=by simp [Files.pair,Relativized.Counter.Tagged.pairWord,Fields.unary,tally,List.append_assoc]
    rw [form];change (FinitePass.scan dropLength false (tally (y p).length++false::(y p++z p))).2++[]=_;rw [counted,List.append_nil]
  rw [eq_] at r;exact ⟨v,by simpa only [pow_zero,Nat.mul_one] using pv,r⟩
theorem append {α:Type} {s x y z:α→Word} (a:Stage s x y) (b:Stage s x z):Stage s x (fun p=>y p++z p):=
  trans (both a b) (joined s y z)

end Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
#print axioms Paper7.NormalBarrier.SparseWalshCI.LinearPipeline.append

