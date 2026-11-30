import Paper7.NativeValueReplyBlocks
import Paper7.NativeValuePublicReplies

/-! One simultaneous outer query batch followed by an ordinary
computation with the input still available. Variable numbers of these
computations share a single round, without assuming anything about
the count function's answers or the presence of a true query. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
def Post {α:Type} (A:Files.Word→Bool) (s out:α→Files.Word):Prop:=
  ∃r:α→Files.Word,OneRound A s r ∧ Computes (fun a=>pair (s a) (r a)) out
theorem Post.real {α:Type} (F:Input→ℕ) {s out:α→Files.Word} (h:Post (CountBits.oracle F) s out):
    Relative (CountBits.oracle F) s out:=by
  obtain ⟨r,c,k⟩:=h;exact c.public_suffix F (copy s) k
theorem Post.congr {α:Type} {A:Files.Word→Bool} {s out next:α→Files.Word} (h:Post A s out) (eq:∀a,out a=next a):Post A s next:=by
  obtain ⟨r,c,k⟩:=h;exact ⟨r,c,k.congr eq⟩
theorem Post.after {α:Type} {A:Files.Word→Bool} {s out next:α→Files.Word} (h:Post A s out) (op:Computes out next):Post A s next:=by
  obtain ⟨r,c,k⟩:=h;exact ⟨r,c,k.then_ op⟩
theorem Post.before {α:Type} {A:Files.Word→Bool} {s mid out:α→Files.Word} (pre:Prints s mid) (h:Post A mid out):Post A s out:=by
  obtain ⟨r,c,k⟩:=h;let p:=copy (fun a=>pair (s a) (r a))
  exact ⟨r,OneRound.before pre.computes c,((p.first.then_ pre).both p.second).computes.then_ k⟩
theorem Post.admit {α:Type} {A:Files.Word→Bool} {s out:α→Files.Word} {f:α→Bool}
    (h:Post A s out) (flag:Prints s (fun a=>[f a])):Post A s (fun a=>if f a then out a else []):=by
  obtain ⟨r,c,k⟩:=h;let p:=fun a=>pair (s a) (r a)
  exact ⟨r,c,(MaskFile.choose ((copy p).first.then_ flag) (Capped.totalize k) (constant p [])).computes⟩
theorem Post.many {α:Type} {A:Files.Word→Bool} (s:α→Files.Word) (N:α→ℕ) (f:(a:α)→Fin (N a)→Files.Word)
    (size_:Prints s (fun a=>tally (N a))) (steps:Post A (ReplyBlocks.item s N) (fun v=>f v.1 v.2)):
    Post A s (fun a=>(List.finRange (N a)).flatMap (f a)):=by
  obtain ⟨r,c,k⟩:=steps
  let words:=fun (a:α) (i:Fin (N a))=>r ⟨a,i⟩
  have whole:=OneRound.many s N words size_ c
  have orig:=ReplyBlocks.source s N words
  have returned:=ReplyBlocks.chunk s N words c.measured
  let input:=ReplyBlocks.outer s N words
  have block_:Prints (ReplyBlocks.request s N words) (fun v=>f v.1 v.2):=(orig.both returned).then_ (Capped.totalize k)
  exact ⟨ReplyBlocks.flat N words,whole,(ChoiceGrid.collect input N f ((copy input).first.then_ size_) block_).computes⟩

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.Post.many
#print axioms Paper7.NativeValueOracle.Post.real
