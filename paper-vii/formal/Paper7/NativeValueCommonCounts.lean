import Paper7.NativeValueCommonDispatch

/-! A finite sum of actual one-inner-round accepting-path predicates
has a single genuine outer relative counting verifier. Its input tag
is physically written and read before the declared witness is examined.
Zero padding retains exactly one accepting encoding per witness. -/
noncomputable section
namespace Paper7.NativeValueOracle.Common
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Prints Computes OneRound
set_option maxHeartbeats 950000

structure Problem where
  Index:Type
  src:Index→Files.Word
  width:Index→ℕ
  test:Padding.Var width→Bool
def Problem.witness (P:Problem) (p:Padding.Var P.width):Files.Word:=pair (P.src p.1) (List.ofFn p.2)
def Problem.count (P:Problem) (i:P.Index):ℕ:=Nat.card {y:Fin (P.width i)→Bool//P.test ⟨i,y⟩=true}
structure Checked (O:Input→ℕ) (P:Problem):Prop where
  width:Prints P.src (fun i=>tally (P.width i))
  predicate:Post (CountBits.oracle O) P.witness (fun p=>[P.test p])
structure Coding (F:Input→ℕ) (P:Problem) where
  word:P.Index→Files.Word
  print:Prints P.src word
  correct:∀i,F (Fields.word (word i))=P.count i

def combined (P Q:Problem):Problem where
  Index:=P.Index⊕Q.Index
  src:=marked P.src Q.src
  width:=Sum.elim P.width Q.width
  test:=fun v=>match v with | ⟨.inl a,y⟩=>P.test ⟨a,y⟩ | ⟨.inr b,y⟩=>Q.test ⟨b,y⟩

def split (P Q:Problem):Padding.Var (combined P Q).width→Padding.Var P.width⊕Padding.Var Q.width
  | ⟨.inl a,y⟩=>.inl ⟨a,y⟩
  | ⟨.inr b,y⟩=>.inr ⟨b,y⟩

theorem combined_checked {O:Input→ℕ} {P Q:Problem} (p:Checked O P) (q:Checked O Q):Checked O (combined P Q):=by
  have count_:Prints (combined P Q).src (fun a=>tally ((combined P Q).width a)):=by
    apply (files p.width q.width).congr;intro z;cases z <;>rfl
  refine ⟨count_,?_⟩
  let raw:=(combined P Q).witness
  have saved:Prints raw (fun z=>pair [tag z.1] (Sum.elim P.src Q.src z.1)):=by
    apply (copy raw).first.congr;intro z;exact congrFun (spelling P.src Q.src) z.1
  have prep:Prints raw ((marked P.witness Q.witness)∘split P Q):=by
    apply (saved.first.both (saved.second.both (copy raw).second)).congr
    rintro ⟨a,y⟩;cases a <;>rfl
  apply (Post.before prep (reindex (post p.predicate q.predicate) (split P Q))).congr
  rintro ⟨a,y⟩;cases a <;>rfl

theorem compiled (O:Input→ℕ) (std:CountCompiler.IsCount O) (P:Problem) (p:Checked O P):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ Nonempty (Coding F P):=by
  obtain ⟨ans,calls,pred⟩:=staged O std p.predicate
  obtain ⟨F,member,same⟩:=Padding.count O std P.src P.width p.width ans P.test calls pred
  exact ⟨F,member,⟨P.src,copy P.src,same⟩⟩

def Coding.left {F:Input→ℕ} {P Q:Problem} (c:Coding F (combined P Q)):Coding F P:=
  ⟨c.word∘Sum.inl,((constant P.src [false]).both (copy P.src)).then_ (c.print.reindex Sum.inl),fun a=>c.correct (.inl a)⟩
def Coding.right {F:Input→ℕ} {P Q:Problem} (c:Coding F (combined P Q)):Coding F Q:=
  ⟨c.word∘Sum.inr,((constant Q.src [true]).both (copy Q.src)).then_ (c.print.reindex Sum.inr),fun b=>c.correct (.inr b)⟩

def Upper (O:Input→ℕ) (D:Addresses.Family):Prop:=∃P:Problem,Checked O P ∧
    ∀F:Input→ℕ,Coding F P→Post (CountBits.oracle F) D.source D.value
theorem join {O:Input→ℕ} {D E:Addresses.Family} (left:Upper O D) (right:Upper O E):Upper O (D.join E):=by
  obtain ⟨P,pc,go⟩:=left;obtain ⟨Q,qc,run_⟩:=right
  exact ⟨combined P Q,combined_checked pc qc,fun F c=>post (go F c.left) (run_ F c.right)⟩
theorem realized {O:Input→ℕ} (std:CountCompiler.IsCount O) {D:Addresses.Family} (h:Upper O D):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ Post (CountBits.oracle F) D.source D.value:=by
  obtain ⟨P,p,go⟩:=h;obtain ⟨F,mem,⟨c⟩⟩:=compiled O std P p;exact ⟨F,mem,go F c⟩
theorem Coding.bits {F:Input→ℕ} {P:Problem} (c:Coding F P) (w:P.Index→ℕ) (width:Prints P.src (fun i=>tally (w i))):
    OneRound (CountBits.oracle F) P.src (fun i=>NativeBinary.encode (w i) ((P.count i:ℕ):FinitePrecision.Word (w i))):=by
  have word_:Prints P.src (fun i=>Fields.bits (Fields.word (c.word i))):=c.print.congr (fun _=>(Fields.bits_word _).symm)
  exact (count_word P.src (fun i=>Fields.word (c.word i)) w F word_ width).congr (fun i=>by rw [c.correct i])

end Paper7.NativeValueOracle.Common
#print axioms Paper7.NativeValueOracle.Common.combined_checked
#print axioms Paper7.NativeValueOracle.Common.realized
