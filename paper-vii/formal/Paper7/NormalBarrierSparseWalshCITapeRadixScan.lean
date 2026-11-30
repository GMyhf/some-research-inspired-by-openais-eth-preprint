import Paper7.NormalBarrierSparseWalshCITapeRadixData
import Paper7.WordMultiTapeTerminalRuns

/-! A fixed three-tape transducer reads one marked glyph in two real
steps, optionally emitting two output glyphs. The first input tape
supplies the false-key pass, and the duplicate supplies the true pass. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming QuotientRecovery.WalshTape

structure Mode_ where
  side : Bool
  done_ : Bool
  waiting : Bool
  phase : Phase
  second : Digit

def phaseBits : Phase→Bool×Bool
  | .take=>(false,false) | .key=>(false,true) | .data_=>(true,false) | .skip=>(true,true)
def fromBits : Bool→Bool→Phase
  | false,false=>.take | false,true=>.key | true,false=>.data_ | true,true=>.skip

def codec : Alphabet Mode_ 8 where
  put x:=![x.side,x.done_,x.waiting,(phaseBits x.phase).1,(phaseBits x.phase).2,
    (symbol.put x.second) 0,(symbol.put x.second) 1,(symbol.put x.second) 2]
  get v:=⟨v 0,v 1,v 2,fromBits (v 3) (v 4),if v 7 then some (v 5,v 6) else none⟩
  exact x:=by rcases x with ⟨s,h,g,p,m⟩;cases p <;> cases m <;> rfl

def ready (side : Bool) (p : Phase) : Mode_ := ⟨side,false,false,p,none⟩
def pending (side : Bool) (m : Move) : Mode_ := ⟨side,false,true,m.phase,m.b⟩
def end_ : Mode_ := ⟨true,true,false,.skip,none⟩
def rule (m : Mode_) (l r : Digit) : Rule Mode_ Digit :=
  if m.done_ then ⟨m,1,1,none⟩ else if m.waiting then
    ⟨ready m.side m.phase,if m.side then 1 else 2,if m.side then 2 else 1,m.second.map some⟩
  else match (if m.side then r else l) with
    | none=>⟨if m.side then end_ else ready true .skip,1,1,none⟩
    | some c=>let a:=atom m.side m.phase c;⟨pending m.side a,1,1,a.a.map some⟩

def schema : Schema Mode_ Digit Digit Digit 8 4 := ⟨codec,symbol,symbol,symbol.put,none,rule⟩
def device := haltMachine schema Mode_.done_
theorem same_run (f : ℤ→Digit) (s : State Mode_ Digit) (n : ℕ) :
    run device (config schema f f s) n=run (Streaming.machine schema) (config schema f f s) n := by
  apply halt_run;intro m x y h;simp [schema,rule,h]

def frame_ (s : Bool) (m : Mode_) (p other : ℤ) (bs : List Digit) : State Mode_ Digit :=
  ⟨m,if s then other else p,if s then p else other,bs⟩

def tokens (xs : List Glyph) : List Digit := xs.map some

set_option maxRecDepth 8000 in
theorem two (f : ℤ→Digit) (s : Bool) (p : Phase) (j k : ℤ) (out : List Digit) (x : Glyph) (got : f j=some x) :
    let a:=atom s p x
    Runs schema f f (frame_ s (ready s p) j k out) 2
      (frame_ s (ready s a.phase) (j+1) k (out++tokens (a.a.toList++a.b.toList))) := by
  let a:=atom s p x
  let mid:=frame_ s (pending s a) j k (out++(a.a.map some).toList)
  have first_:Runs schema f f (frame_ s (ready s p) j k out) 1 mid := by
    apply (single schema f f _).trans
    apply congrArg (config schema f f)
    cases s <;> simp [next,schema,rule,mid,a,ready,pending,frame_,got,displacement]
  have last_:Runs schema f f mid 1 (frame_ s (ready s a.phase) (j+1) k (out++tokens (a.a.toList++a.b.toList))) := by
    apply (single schema f f _).trans
    apply congrArg (config schema f f)
    cases s <;> simp [next,schema,rule,mid,ready,pending,frame_,displacement,tokens,Option.toList_map,List.append_assoc]
  exact @Streaming.Runs.chain _ _ _ _ _ _ schema f f _ mid _ 1 1 first_ last_

set_option maxRecDepth 8000 in
theorem scan (f : ℤ→Digit) (s : Bool) (p : Phase) (j k : ℤ) (out : List Digit) (xs : List Glyph)
    (items : ∀i:Fin xs.length,f (j+i.val)=some (xs.get i)) :
    let a:=stream s p xs
    Runs schema f f (frame_ s (ready s p) j k out) (2*xs.length)
      (frame_ s (ready s a.1) (j+xs.length) k (out++tokens a.2)) := by
  induction xs generalizing p j out with
  | nil=>simp [stream,tokens,frame_,Runs,run]
  | cons x xs ih=>
    let a:=atom s p x
    have head_:f j=some x:=by simpa using items ⟨0,by simp⟩
    have tail_ (i:Fin xs.length) : f ((j+1)+i.val)=some (xs.get i) := by
      simpa only [List.get_cons_succ,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℤ)] using items i.succ
    have first_:=two f s p j k out x head_
    have last_:=ih a.phase (j+1) (out++tokens (a.a.toList++a.b.toList)) tail_
    have path:=first_.chain schema last_
    simpa only [stream,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm 2,Nat.cast_add,Nat.cast_one,
      add_assoc,add_comm (1:ℤ),tokens,List.map_append,List.append_assoc,a] using path

end Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native.scan
