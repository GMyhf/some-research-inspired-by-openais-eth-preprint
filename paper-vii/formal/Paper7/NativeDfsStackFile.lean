import Paper7.NativeDfsLocalDispatcher
import Paper7.NativeDfsLeafProductLoop
/-! A pending frame is prepended to the front of a flat file. The
larger ancestor tail occurs exactly once at every prepend, so the
physical stack size is linear in the sum of all live frame lengths. -/
namespace Paper7.NativeDfsControl.StackFile
open Files

def stack:List Word→Word
  | []=>[]
  | s::ss=>true::pair s (stack ss)

def current (c:Word) (ss:List Word):Word:=false::pair c (stack ss)
def resume (s y:Word):Word:=true::pair s y

theorem pushed (s:Word) (ss:List Word):(stack (s::ss)).length=2*s.length+(stack ss).length+2:=by
  rw [stack,List.length_cons,NativeDfsLeaf.Product.pair_size]

theorem extent (ss:List Word):(stack ss).length=ss.foldr (fun s n=>2*s.length+2+n) 0:=by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>rw [pushed,List.foldr_cons,ih];omega

theorem bounded (ss:List Word) (M:ℕ) (sizes:∀x∈ss,x.length≤M):(stack ss).length≤ss.length*(2*M+2):=by
  induction ss with
  | nil=>simp [stack]
  | cons s ss ih=>
    have h:=ih (fun x hx=>sizes x (List.mem_cons_of_mem s hx));have a:=sizes s List.mem_cons_self
    rw [pushed,List.length_cons,Nat.add_mul,Nat.one_mul];omega

inductive Event where
  | advance (next:Word)
  | descend (child parent:Word)
  | complete (value:Word)

def Event.code:Event→Word
  | .advance s=>false::false::s
  | .descend c p=>false::true::pair c p
  | .complete y=>true::y

def Event.message:Event→List Word→Word
  | .advance n,ss=>current n ss
  | .descend c p,ss=>current c (p::ss)
  | .complete y,[]=>true::y
  | .complete y,p::ss=>current (resume p y) ss

structure Response where
  event:Event
  caller:Word
  prior:List Word

def Response.reply (a:Response):Word:=pair a.event.code (current a.caller a.prior)
def Response.out (a:Response):Word:=a.event.message a.prior

def Response.saved (a:Response):Word:=stack a.prior

theorem pending:Prints Response.reply Response.saved:=by
  let q:=copy Response.reply
  exact (q.second.then_ (dropOne (fun _:Response=>false) (fun a=>pair a.caller (stack a.prior)))).second

end Paper7.NativeDfsControl.StackFile
#print axioms Paper7.NativeDfsControl.StackFile.bounded
