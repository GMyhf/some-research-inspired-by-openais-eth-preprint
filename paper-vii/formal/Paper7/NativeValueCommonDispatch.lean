import Paper7.NativeValueSpaceAllAddresses

/-! Finite dispatch for one-round oracle algorithms sharing an oracle.
The ordinary suffix sees the same immutable input as the request
writer. It reads the actual public tag to select the correct suffix. -/
noncomputable section
namespace Paper7.NativeValueOracle.Common
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Prints Computes OneRound
set_option maxHeartbeats 750000

variable {L R:Type}
def tag:L⊕R→Bool:=Sum.elim (fun _=>false) (fun _=>true)
def marked (l:L→Files.Word) (r:R→Files.Word):L⊕R→Files.Word:=Sum.elim (fun a=>pair [false] (l a)) (fun b=>pair [true] (r b))
theorem spelling (l:L→Files.Word) (r:R→Files.Word):marked l r=fun a=>pair [tag a] (Sum.elim l r a):=by funext a;cases a <;>rfl
theorem flag (l:L→Files.Word) (r:R→Files.Word):Prints (marked l r) (fun a=>[tag a]):=by rw [spelling];exact (copy _).first
theorem cover (a:L⊕R):(∃z:L,a=Sum.inl z ∧ tag a=false)∨∃z:R,a=Sum.inr z ∧ tag a=true:=by
  cases a with | inl z=>exact .inl ⟨z,rfl,rfl⟩ | inr z=>exact .inr ⟨z,rfl,rfl⟩
theorem files {s v:L→Files.Word} {t w:R→Files.Word} (left:Prints s v) (right:Prints t w):
    Prints (marked s t) (Sum.elim v w):=by
  exact partition _ _ tag (flag s t) Sum.inl Sum.inr ((copy ((marked s t)∘Sum.inl)).second.then_ left)
    ((copy ((marked s t)∘Sum.inr)).second.then_ right) cover
theorem batch {A:Files.Word→Bool} {s v:L→Files.Word} {t w:R→Files.Word} (left:OneRound A s v) (right:OneRound A t w):
    OneRound A (marked s t) (Sum.elim v w):=by
  unfold OneRound at left right ⊢
  obtain ⟨p,prep,one⟩:=left;obtain ⟨q,ready,two⟩:=right;let qs:=Sum.elim p q
  have ask:Computes (marked s t) (fun z=>Scratch.Map.records (qs z)):=by
    apply (files (Capped.totalize prep) (Capped.totalize ready)).computes.congr
    intro z;cases z <;>rfl
  exact ⟨qs,ask,fun z=>by cases z with | inl a=>exact one a | inr b=>exact two b⟩

theorem post {A:Files.Word→Bool} {s v:L→Files.Word} {t w:R→Files.Word} (left:Post A s v) (right:Post A t w):
    Post A (marked s t) (Sum.elim v w):=by
  obtain ⟨p,prep,one⟩:=left;obtain ⟨q,ready,two⟩:=right
  let reply:=Sum.elim p q
  let src:=fun z=>pair (marked s t z) (reply z)
  have tags:=((copy src).first.then_ (flag s t))
  refine ⟨reply,batch prep ready,?_⟩
  apply Computes.partition src (Sum.elim v w) tag tags Sum.inl Sum.inr _ _ cover
  · let c:=copy (src∘Sum.inl);exact (c.first.second.both c.second).computes.then_ one
  · let c:=copy (src∘Sum.inr);exact (c.first.second.both c.second).computes.then_ two

theorem ofRound {α:Type} {A:Files.Word→Bool} {s v:α→Files.Word} (h:OneRound A s v):Post A s v:=⟨v,h,(copy _).second.computes⟩
theorem ofStage {α:Type} {O:Input→ℕ} {s v:α→Files.Word} (h:Stage O s v):Post (CountBits.oracle O) s v:=by
  obtain ⟨p,ask,ret⟩:=h;exact ⟨p,ask,(copy _).second.computes.then_ ret⟩
theorem staged {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) {s v:α→Files.Word}
    (h:Post (CountBits.oracle O) s v):Stage O s v:=by
  obtain ⟨p,ask,ret⟩:=h
  exact ⟨fun a=>pair (s a) (p a),OneRound.left_data O std (copy s) ask,ret⟩
theorem reindex {α β:Type} {A:Files.Word→Bool} {s v:α→Files.Word} (h:Post A s v) (f:β→α):
    Post A (s∘f) (v∘f):=by obtain ⟨p,ask,ret⟩:=h;exact ⟨p∘f,ask.reindex f,ret.reindex f⟩

end Paper7.NativeValueOracle.Common
#print axioms Paper7.NativeValueOracle.Common.post
#print axioms Paper7.NativeValueOracle.Common.staged
