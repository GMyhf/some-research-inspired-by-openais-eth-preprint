import Paper7.WordMultiTapeTerminalRuns
import Paper7.NativeBinaryWords

/-! Little-endian Walsh butterfly columns. At the first bit of each
coefficient the sum and difference carries are reset in the finite control,
so an arbitrary sequence of word pairs uses a single linear tape pass. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

structure Mode where
  halted:Bool
  plus:Bool
  minus:Bool
  deriving DecidableEq
structure Column where
  start:Bool
  a:Bool
  b:Bool
  deriving DecidableEq
abbrev Digit:=Option (Bool×Bool)
abbrev Port:=Option (Bool×Bool×Bool)
def left (c:Column):Digit:=some (c.start,c.a)
def right (c:Column):Digit:=some (c.start,c.b)
def entry:Mode:=⟨false,false,true⟩
def done_:Mode:=⟨true,false,true⟩
def add (m:Mode) (c:Column):=BitStream.column c.a c.b (if c.start then false else m.plus)
def sub (m:Mode) (c:Column):=BitStream.column c.a (!c.b) (if c.start then true else m.minus)
def advance_ (m:Mode) (c:Column):Mode:=⟨false,(add m c).2,(sub m c).2⟩
def emit (m:Mode) (c:Column):Port:=some (c.start,(add m c).1,(sub m c).1)

def controls:Alphabet Mode 3 where
  put m:=![m.halted,m.plus,m.minus]
  get v:=⟨v 0,v 1,v 2⟩
  exact _:=rfl
def symbol:Alphabet Digit 4 where
  put x:=x.elim (fun _=>false) (fun s=>![s.1,s.2,true,false])
  get v:=if v 2 then some (v 0,v 1) else none
  exact x:=by cases x <;>rfl
def output (x:Port):Fin 4→Bool:=x.elim (fun _=>false) (fun c=>![c.1,c.2.1,c.2.2,true])
def rule (m:Mode) (x y:Digit):Rule Mode Port:=
  if m.halted then ⟨m,1,1,none⟩ else
  match x,y with
  | some (s,a),some (_,b)=>let c:Column:=⟨s,a,b⟩;⟨advance_ m c,2,2,some (emit m c)⟩
  | _,_=>⟨done_,1,1,none⟩
def device:Schema Mode Digit Digit Port 3 4:=⟨controls,symbol,symbol,output,none,rule⟩
def worker:=haltMachine device Mode.halted

def finish : Mode→List Column→Mode
  | m,[]=>m
  | m,x::xs=>finish (advance_ m x) xs
def bytes : Mode→List Column→List Port
  | _,[]=>[]
  | m,x::xs=>emit m x::bytes (advance_ m x) xs
theorem live (m:Mode) (xs:List Column) (start:m.halted=false):(finish m xs).halted=false:=by
  induction xs generalizing m with
  | nil=>exact start
  | cons a xs ih=>exact ih (advance_ m a) rfl

theorem scan (xs:List Column) (f g:ℤ→Digit) (m:Mode) (p q:ℤ) (old:List Port) (on_:m.halted=false)
    (L:∀i:Fin xs.length,f (p+i.val)=left (xs.get i))
    (R:∀i:Fin xs.length,g (q+i.val)=right (xs.get i)):
    Runs device f g ⟨m,p,q,old⟩ xs.length ⟨finish m xs,p+xs.length,q+xs.length,old++bytes m xs⟩:=by
  induction xs generalizing m p q old with
  | nil=>simp [Runs,run,finish,bytes]
  | cons c xs ih=>
    have l:f p=left c:=by simpa using L ⟨0,by simp⟩
    have r:g q=right c:=by simpa using R ⟨0,by simp⟩
    have first:Runs device f g ⟨m,p,q,old⟩ 1 ⟨advance_ m c,p+1,q+1,old++[emit m c]⟩:=by
      simpa only [next,l,r,device,rule,on_,Bool.false_eq_true,if_false,left,right,displacement,Option.toList_some] using
        single device f g ⟨m,p,q,old⟩
    have more:=ih (advance_ m c) (p+1) (q+1) (old++[emit m c]) rfl
      (fun i=>by simpa [add_assoc,add_comm (1:ℤ) (i.val:ℤ)] using L ⟨i.val+1,by simp⟩)
      (fun i=>by simpa [add_assoc,add_comm (1:ℤ) (i.val:ℤ)] using R ⟨i.val+1,by simp⟩)
    have all_:=first.chain device more
    simpa [finish,bytes,List.append_assoc,add_assoc,add_comm (1:ℕ) xs.length,add_comm (1:ℤ) (xs.length:ℤ)] using all_

theorem actual (xs:List Column):
    let f:=sym (none:Digit) (xs.map left);let g:=sym (none:Digit) (xs.map right)
    let end_:=config device f g ⟨done_,xs.length,xs.length,bytes entry xs⟩
    run worker (config device f g ⟨entry,0,0,[]⟩) (xs.length+1)=end_ ∧
      worker.table[code (read end_)]=none:=by
  let f:=sym (none:Digit) (xs.map left);let g:=sym (none:Digit) (xs.map right)
  have loc (a:Column→Digit) (i:Fin xs.length):sym (none:Digit) (xs.map a) i.val=a (xs.get i):=by
    simp [sym,i.isLt]
  have pass:=scan xs f g entry 0 0 [] rfl (fun i=>by simpa only [zero_add] using loc left i)
    (fun i=>by simpa only [zero_add] using loc right i)
  simp only [zero_add,List.nil_append] at pass
  have stop:f xs.length=none:=by simp [f,sym]
  have prior:=(live entry xs rfl)
  have last:Runs device f g ⟨finish entry xs,xs.length,xs.length,bytes entry xs⟩ 1
      ⟨done_,xs.length,xs.length,bytes entry xs⟩:=by
    simpa [next,device,rule,prior,stop,displacement] using
      single device f g ⟨finish entry xs,xs.length,xs.length,bytes entry xs⟩
  refine ⟨?_,by rw [worker,halt_table];rfl⟩
  rw [worker,halt_run device Mode.halted (by intro m a b h;simp [device,rule,h])]
  exact pass.chain device last

end Paper7.NormalBarrier.QuotientRecovery.WalshTape
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.actual

