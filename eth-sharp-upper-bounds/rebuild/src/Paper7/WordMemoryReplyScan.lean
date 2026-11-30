import Paper7.WordMemoryBoundedRelation

/-! Construct the true read replies from the actual chronological write
history. Only the at-most T earlier request records are searched, and the
b address bits and B data bits are charged independently. -/
namespace Paper7.WordSimulation.PackedLog.Reply
open Arithmetic

abbrev Pins (b B : ℕ) := SourcePin b B→Bool

def addressOf (r : Pins b B) := (bitWord (fun j=>r (.addr j))).toFin
def wordOf (r : Pins b B) := bitWord (fun j=>r (.word j))

def history : (h : ℕ)→(Fin h→Pins b B)→Memory b B
  | 0,_=>fun _=>0
  | h+1,rows=>afterWrite (history h (fun j=>rows j.succ)) (rawAction (rows 0))

def matchGate (q r : SourcePin b B→I) : Block I Unit :=
  Block.combine (· && ·) (.binary (· && ·) (r .active) (r .write))
    (Block.equal b (fun j=>q (.addr j)) (fun j=>r (.addr j)))

theorem addr_eq (q r : Pins b B) : (∀j,q (.addr j)=r (.addr j)) ↔ addressOf q=addressOf r := by
  constructor
  · intro h;exact congrArg (fun x : Fin b→Bool=>(bitWord x).toFin) (funext h)
  · intro h j
    have e:=congrArg (fun x=>BitVec.ofFin x) h
    change BitVec.ofFin (bitWord _).toFin=BitVec.ofFin (bitWord _).toFin at e
    simp only [BitVec.ofFin_toFin] at e
    simpa only [bitWord_digit] using congrArg (fun x : BitVec b=>x.getLsbD j.val) e

theorem match_value (q r : SourcePin b B→I) (v : I→Bool) :
    (matchGate q r).run v ()= ((v (r .active) && v (r .write)) && decide (addressOf (v ∘ q)=addressOf (v ∘ r))) := by
  simp only [matchGate,Block.run_combine,Block.run,Block.run_equal]
  exact congrArg (fun t=>(v (r .active) && v (r .write)) && t) (decide_eq_decide.mpr (addr_eq (v ∘ q) (v ∘ r)))

theorem updated (mem : Memory b B) (q r : Pins b B) :
    afterWrite mem (rawAction r) (addressOf q) =
      if (r .active && r .write) && decide (addressOf q=addressOf r) then wordOf r else mem (addressOf q) := by
  unfold addressOf wordOf
  cases a : r .active <;> cases w : r .write <;> simp [rawAction,afterWrite,Function.update_apply,a,w]

def scan (q : SourcePin b B→I) : (h : ℕ)→(Fin h→SourcePin b B→I)→Block I (Fin B)
  | 0,_=>(Block.constant false).project (fun _=>())
  | h+1,r=>
    let older:=scan q h (fun i=>r i.succ)
    let head:=Block.fork (matchGate q (r 0)) (.wire (fun j=>r 0 (.word j)))
    Block.seq (Block.fork head older) (Block.muxVector (.inl (.inl ())) (fun j=>.inl (.inr j)) Sum.inr)

theorem scan_value (q : SourcePin b B→I) (v : I→Bool) (h : ℕ) (r : Fin h→SourcePin b B→I) :
    (scan q h r).run v=bits (history h (fun i=>v ∘ r i) (addressOf (v ∘ q))) := by
  induction h with
  | zero=>funext j;exact (Nat.zero_testBit j.val).symm
  | succ h ih=>
    funext j
    simp only [scan,Block.run,Block.run_muxVector,Sum.elim_inl,Sum.elim_inr,match_value,history,updated]
    rw [ih]
    simp only [Function.comp_apply]
    split
    next _=>exact (bitWord_digit (fun k=>v (r 0 (.word k))) j).symm
    next _=>rfl

theorem scan_cost (q : SourcePin b B→I) (h : ℕ) (r : Fin h→SourcePin b B→I) :
    (scan q h r).gates=1+h*(2*b+3+3*B) := by
  induction h with
  | zero=>simp [scan,Block.gates]
  | succ h ih=>simp only [scan,Block.gates,Block.gates_muxVector,matchGate,Block.gates_combine,Block.gates_equal,ih];ring

def reply (q : SourcePin b B→I) (h : ℕ) (r : Fin h→SourcePin b B→I) : Block I (Fin B) :=
  (.seq (.fork (.binary (fun a w=>a && !w) (q .active) (q .write)) (scan q h r))
    (Block.vector B (fun j=>.binary (· && ·) (.inl ()) (.inr j))))

theorem reply_value (q : SourcePin b B→I) (v : I→Bool) (h : ℕ) (r : Fin h→SourcePin b B→I) :
    (reply q h r).run v=bits (response (history h (fun i=>v ∘ r i)) (rawAction (v ∘ q))) := by
  funext j
  simp only [reply,Block.run,Block.run_vector,Sum.elim_inl,Sum.elim_inr,scan_value]
  cases a : v (q .active) <;> cases w : v (q .write) <;> simp [rawAction,response,Function.comp_apply,a,w,addressOf,bits]

theorem reply_cost (q : SourcePin b B→I) (h : ℕ) (r : Fin h→SourcePin b B→I) :
    (reply q h r).gates=2+B+h*(2*b+3+3*B) := by simp [reply,Block.gates,scan_cost];omega

end Paper7.WordSimulation.PackedLog.Reply
#print axioms Paper7.WordSimulation.PackedLog.Reply.reply_value
#print axioms Paper7.WordSimulation.PackedLog.Reply.reply_cost
