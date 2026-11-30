import Paper7.NormalBarrierSparseWalshCITapeRadixUnpack
import Paper7.NormalBarrierSparseWalshCITapeRadixLoad
import Paper7.WordMultiTapeTerminalRuns

/-! A sequential two-step serializer writes both the type bit and the
value bit of every sorted symbol onto a blank result tape, then
rewinds that result. No key or payload width is needed for export. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RadixInput.Export
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming QuotientRecovery.WalshTape

structure Mode where
  second : Bool
  done_ : Bool
def codec : Alphabet Mode 2 where
  put s:=![s.second,s.done_]
  get v:=⟨v 0,v 1⟩
  exact _:=rfl
def ready : Mode:=⟨false,false⟩
def nextBit : Mode:=⟨true,false⟩
def finish : Mode:=⟨false,true⟩
def mark (b:Bool):Digit:=some (false,b)
def rule (s:Mode) (d:Digit) (_:Digit) : Rule Mode Digit :=
  if s.done_ then ⟨s,1,1,none⟩ else
    match d with
    | none=>⟨finish,1,1,none⟩
    | some p=>if s.second then ⟨ready,2,1,some (mark p.2)⟩ else ⟨nextBit,1,1,some (mark p.1)⟩
def schema:Schema Mode Digit Digit Digit 2 4:=⟨codec,symbol,symbol,symbol.put,none,rule⟩
def dev:=haltMachine schema Mode.done_
def st (s:Mode) (j:ℤ) (out:List Digit):State Mode Digit:=⟨s,j,0,out⟩
def bytes (xs:List Cell_):= (packed xs).map mark

theorem both_bits (f:ℤ→Digit) (j:ℤ) (out:List Digit) (p:Cell_) (val:f j=some p) :
    Runs schema f f (st ready j out) 2 (st ready (j+1) (out++[mark p.1,mark p.2])) := by
  let mid:=st nextBit j (out++[mark p.1])
  have first:Runs schema f f (st ready j out) 1 mid:=by
    apply (single schema f f _).trans;apply congrArg (config schema f f);simp [next,schema,rule,st,mid,ready,val,displacement]
  have second:Runs schema f f mid 1 (st ready (j+1) (out++[mark p.1,mark p.2])):=by
    apply (single schema f f _).trans;apply congrArg (config schema f f);simp [next,schema,rule,st,mid,nextBit,val,displacement,List.append_assoc]
  exact @Streaming.Runs.chain _ _ _ _ _ _ schema f f _ mid _ 1 1 first second

theorem scanned (f:ℤ→Digit) (j:ℤ) (out:List Digit) (xs:List Cell_)
    (items:∀i:Fin xs.length,f (j+i.val)=some (xs.get i)) :
    Runs schema f f (st ready j out) (2*xs.length) (st ready (j+xs.length) (out++bytes xs)) := by
  induction xs generalizing j out with
  | nil=>simp [bytes,packed,st,Runs,run]
  | cons a xs ih=>
    have first:=both_bits f j out a (by simpa using items ⟨0,by simp⟩)
    have more (i:Fin xs.length):f ((j+1)+i.val)=some (xs.get i):=by
      simpa only [List.get_cons_succ,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℤ)] using items i.succ
    have last:=ih (j+1) (out++[mark a.1,mark a.2]) more
    have both:=first.chain schema last
    simpa [bytes,packed,Nat.mul_add,Nat.add_comm 2,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℤ),List.append_assoc] using both

def worker:Files.Routine:=⟨2,dev,codec.put ready,codec.put finish⟩
def tail (xs:List Cell_):Files.Layout:=
  ⟨Interpreter.pick xs.length 0 (bytes xs).length,Interpreter.pick (tokens xs) (tokens xs) (bytes xs)⟩
def results (xs:List Cell_):=Files.atOrigin (tail xs) 2
def routine:=Files.seq worker (Files.home 2)

theorem bytes_len (xs:List Cell_):(bytes xs).length=2*xs.length:=by
  induction xs with | nil=>rfl | cons a xs ih=>change (mark a.1::mark a.2::bytes xs).length=2*(xs.length+1);simp;omega

theorem written (xs:List Cell_) : Files.Runs worker (Files.dup (tokens xs)) (tail xs) (2*xs.length+1) := by
  let f:=TapeRadix.Native.source xs
  have begin_:=scanned f 0 [] xs (TapeRadix.Native.inside xs)
  simp only [zero_add,List.nil_append] at begin_
  have end_:f xs.length=none:=TapeRadix.Native.outside xs
  have stop:Runs schema f f (st ready xs.length (bytes xs)) 1 (st finish xs.length (bytes xs)):=by
    apply (single schema f f _).trans;apply congrArg (config schema f f);simp [next,schema,rule,st,ready,end_,displacement]
  have full:=begin_.chain schema stop
  have eq_:∀v n,run dev (config schema f f v) n=run (Streaming.machine schema) (config schema f f v) n:=by
    intro v n;apply halt_run;intro m x y h;simp [schema,rule,h]
  change run (Streaming.machine schema) (config schema f f (st ready 0 [])) _ = _ at full
  rw [←eq_] at full
  have origin:config schema f f (st ready 0 [])=Files.media (Files.dup (tokens xs)) worker.entry_:=by
    apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
    · funext i;fin_cases i <;>rfl
    · funext i z h;fin_cases i <;>rfl
  have done_:config schema f f (st finish xs.length (bytes xs))=Files.media (tail xs) worker.exit_:=by
    apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
    · funext i;fin_cases i <;>rfl
    · funext i z h;fin_cases i <;>rfl
  have halt_:Repeat.fetch dev (config schema f f (st finish xs.length (bytes xs)))=none:=by
    exact (halt_table schema Mode.done_ f f (st finish xs.length (bytes xs))).trans rfl
  rw [origin,done_] at full;rw [done_] at halt_
  exact ⟨_,le_rfl,full,halt_⟩

theorem exported (xs:List Cell_) : Files.Runs routine (Files.dup (tokens xs)) (results xs) (4*xs.length+4) := by
  have live:Files.live (bytes xs):=by intro d hd;obtain ⟨_,_,rfl⟩:=List.mem_map.mp hd;rfl
  have back:=Files.rewound 2 (tail xs) (bytes xs).length rfl le_rfl live
  obtain ⟨t,ct,exec,stop⟩:=Files.both (written xs) back
  rw [bytes_len] at ct
  exact ⟨t,by omega,exec,stop⟩

end Paper7.NormalBarrier.SparseWalshCI.RadixInput.Export
#print axioms Paper7.NormalBarrier.SparseWalshCI.RadixInput.Export.exported

