import Paper7.NormalBarrierTracePhysicalVotes
import Paper7.NormalBarrierTracePhysicalCompare

/-! Read, compare and update a complete majority record from its four
file fields. Every increment runs the physical little-endian carry
program; equality scans every bit of both operands. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
structure Reads {α:Type} (s:α→Word) (w:α→ℕ) (r:α→Registers):Prop where
  seen:Prints s (fun x=>[(r x).seen])
  champ:Prints s (fun x=>mask (w x) (r x).candidate)
  up:Prints s (fun x=>mask (w x) (r x).up)
  down:Prints s (fun x=>mask (w x) (r x).down)
theorem read_regs {α:Type} {s:α→Word} {w:α→ℕ} {r:α→Registers}
    (p:Prints s (fun x=>stored (w x) (r x))):Reads s w r:=by
  let c:=fun x=>mask (w x) (r x).candidate;let u:=fun x=>mask (w x) (r x).up;let d:=fun x=>mask (w x) (r x).down
  let flag:=fun x=>[(r x).seen];let rest:=fun x=>Files.pair (u x) (d x);let all_:=fun x=>Files.pair (c x) (rest x)
  have nums:=p.then_ (snd_ flag all_);have counts:=nums.then_ (snd_ c rest)
  exact ⟨p.then_ (fst_ flag all_),nums.then_ (fst_ c rest),counts.then_ (fst_ u d),counts.then_ (snd_ u d)⟩
theorem write_regs {α:Type} {s:α→Word} {w:α→ℕ} {r:α→Registers} (p:Reads s w r):
    Prints s (fun x=>stored (w x) (r x)):=p.seen.both (p.champ.both (p.up.both p.down))
theorem advance {α:Type} {s:α→Word} (w n:α→ℕ) (old:Prints s (fun x=>mask (w x) (n x)))
    (small:∀x,n x<2^w x):Prints s (fun x=>mask (w x) (n x+1)):=by
  let job:=fun x:α=>(⟨w x,n x,small x⟩:Cursor)
  exact (old.then_ (advanced.reindex job)).then_
    (dropOne (fun x=>decide (n x+1=2^w x)) (fun x=>mask (w x) (n x+1)))
theorem update {α:Type} {s:α→Word} (w:α→ℕ) (r:α→Registers) (v:α→ℕ)
    (old:Reads s w r) (new_:Prints s (fun x=>mask (w x) (v x)))
    (small:∀x,let z:=2^w x;(r x).up<z ∧ (r x).down<z ∧ (r x).candidate<z ∧ v x<z):
    Prints s (fun x=>stored (w x) (takeVote (r x) (v x))):=by
  have tie:=equal_words s w (fun x=>(r x).up) (fun x=>(r x).down) old.up old.down (fun x=>⟨(small x).1,(small x).2.1⟩)
  have eq:=equal_words s w (fun x=>(r x).candidate) v old.champ new_ (fun x=>⟨(small x).2.2.1,(small x).2.2.2⟩)
  have dims:=new_.length_.congr (fun x=>congrArg tally (size (w x) (v x)))
  have zero:=equal_words s w v (fun _=>0) new_ (Slice.zeros dims)
    (fun x=>⟨(small x).2.2.2,by change 0<(2:ℕ)^w x;positivity⟩)
  have inc:=advance w (fun x=>(r x).up) old.up (fun x=>(small x).1)
  have dec:=advance w (fun x=>(r x).down) old.down (fun x=>(small x).2.1)
  apply write_regs;constructor
  · apply (choose zero old.seen (constant s [true])).congr;intro x
    by_cases h:v x=0
    · simp [h,takeVote]
    · simp [h,Nat.pos_of_ne_zero h,takeVote]
  · apply (choose tie new_ old.champ).congr;intro x
    by_cases h:(r x).up=(r x).down <;>simp [takeVote,h]
  · apply (choose tie inc (choose eq inc old.up)).congr;intro x
    by_cases t:(r x).up=(r x).down <;>by_cases h:(r x).candidate=v x <;>simp [takeVote,t,h]
  · apply (choose tie old.down (choose eq old.down dec)).congr;intro x
    by_cases t:(r x).up=(r x).down <;>by_cases h:(r x).candidate=v x <;>simp [takeVote,t,h]
end Paper7.NormalBarrier.BinaryModulus.Physical.Voting
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.update

