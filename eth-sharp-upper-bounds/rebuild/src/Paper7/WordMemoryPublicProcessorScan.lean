import Paper7.WordMemoryReplyScan
import Paper7.WordMemoryPublicStaticUpdate

/-! The ordinary witness machine scans prior real requests in chronological
order. A single fixed-size processor block implements one update of the
current read word and the final mask distinguishes reads from other slots. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic MultiTape MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset)

def pinWidth (b B : ℕ):=2+b+B
def pinNo : SourcePin b B → Fin (pinWidth b B)
  | .active=>⟨0,by unfold pinWidth;omega⟩
  | .write=>⟨1,by unfold pinWidth;omega⟩
  | .addr i=>⟨2+i.val,by unfold pinWidth;have:=i.isLt;omega⟩
  | .word i=>⟨2+b+i.val,by unfold pinWidth;have:=i.isLt;omega⟩
def pinAt (i : Fin (pinWidth b B)):SourcePin b B:=
  if h0:i.val=0 then .active else if h1:i.val=1 then .write else
    if h:i.val<2+b then .addr ⟨i.val-2,by omega⟩ else
      .word ⟨i.val-(2+b),by have hi:=i.isLt;unfold pinWidth at hi;omega⟩
theorem pin_at (p : SourcePin b B):pinAt (pinNo p)=p:=by
  cases p with
  | active=>rfl
  | write=>rfl
  | addr i=>simp [pinAt,pinNo,show 2+i.val≠1 by omega,
      show 2+i.val<2+b by have:=i.isLt;omega]
  | word i=>simp [pinAt,pinNo,show 2+b+i.val≠1 by omega,
      show ¬2+b+i.val<2+b by omega]

abbrev ScanIn (b B : ℕ):=(SourcePin b B ⊕ SourcePin b B) ⊕ Fin B
def scanQuery (p : SourcePin b B):ScanIn b B:=.inl (.inl p)
def scanOld (p : SourcePin b B):ScanIn b B:=.inl (.inr p)
def updateWord (b B : ℕ):Block (ScanIn b B) (Fin B):=
  (matchGate scanQuery scanOld).thread (Block.muxVector (.inr ())
    (fun j=>.inl (scanOld (.word j))) (fun j=>.inl (.inr j)))
def observe (q r : Pins b B) (x : Fin B → Bool):ScanIn b B → Bool:=
  Sum.elim (Sum.elim q r) x

theorem updated_word (q r : Pins b B) (mem : Memory b B):
    (updateWord b B).run (observe q r (bits (mem (addressOf q))))=
      bits (afterWrite mem (rawAction r) (addressOf q)):=by
  funext j
  rw [updateWord,Block.run_thread,Block.run_muxVector]
  simp only [Sum.elim_inr,Sum.elim_inl,match_value]
  rw [updated]
  change (if (r .active && r .write) && decide (addressOf q=addressOf r)
    then r (.word j) else bits (mem (addressOf q)) j)=_
  split
  · exact (bitWord_digit (fun i=>r (.word i)) j).symm
  · rfl

def maskReply (b B : ℕ):Block (SourcePin b B ⊕ Fin B) (Fin B):=
  (.binary (fun a w=>a && !w) (.inl .active) (.inl .write):Block (SourcePin b B ⊕ Fin B) Unit).thread
    (Block.vector B (fun j=>.binary (· && ·) (.inr ()) (.inl (.inr j))))

theorem masked (q : Pins b B) (mem : Memory b B):
    (maskReply b B).run (Sum.elim q (bits (mem (addressOf q))))=bits (response mem (rawAction q)):=by
  funext j
  simp only [maskReply,Block.run_thread,Block.run_vector,Block.run,Sum.elim_inl,Sum.elim_inr]
  cases a:q .active <;>cases w:q .write <;>simp [a,w,rawAction,response,addressOf,bits]

def direct (a : Term k):Static.Wire k:=⟨a,false⟩
def pin (base : Term k) (p : SourcePin b B):Static.Wire k:=direct (offset base (pinNo p).val)
def vector (base : Term k) (i : Fin n):Static.Wire k:=direct (offset base i.val)

def scanCell (b B : ℕ) (q r acc tmp : Term k):Family k:=
  Static.update (updateWord b B) B id (Sum.elim (Sum.elim (pin q) (pin r)) (vector acc)) tmp acc
def finishRead (b B : ℕ) (q acc tmp : Term k):Family k:=
  Static.update (maskReply b B) B id (Sum.elim (pin q) (vector acc)) tmp acc

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.updated_word
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.masked
