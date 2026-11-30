import Paper7.NativeBarrierHardPinTidy
import Paper7.CircuitEncodingFile

namespace Paper7.NativeHardPins.RAM
open CircuitEncoding SharedCircuit DefinitionalCNF

def address : Wire (Fin w) k→ℕ
  | .inl i=>i.val
  | .inr i=>w+i.rev.val
theorem before (u:Wire (Fin w) k):address u<w+k:=by cases u with
  | inl i=>exact i.isLt.trans_le (Nat.le_add_right _ _)
  | inr i=>exact Nat.add_lt_add_left i.rev.isLt _
theorem same (u:Wire (Fin w) k):address (lift u)=address u:=by
  cases u with
  | inl i=>rfl
  | inr i=>simp [address,lift,Fin.rev]
theorem current:address (w:=w) (.inr (0:Fin (k+1)))=w+k:=by change w+(k+1-1-0)=_;omega
theorem injective:Function.Injective (address:Wire (Fin w) k→ℕ):=by
  intro x y eq;cases x with
  | inl i=>cases y with
    | inl j=>exact congrArg Sum.inl (Fin.ext eq)
    | inr j=>change i.val=w+j.rev.val at eq;omega
  | inr i=>cases y with
    | inl j=>change w+i.rev.val=j.val at eq;omega
    | inr j=>change w+i.rev.val=w+j.rev.val at eq;have e:i.rev=j.rev:=Fin.ext (by omega);exact congrArg Sum.inr (Fin.rev_injective e)

def fromLocal (w k a:ℕ):ℕ:=if a<w then a else w+(k-1-(a-w))
theorem source_address (u:Wire (Fin w) k):fromLocal w k (Code.address u)=address u:=by
  cases u with
  | inl i=>simp [fromLocal,Code.address,address,i.isLt]
  | inr i=>simp [fromLocal,Code.address,address,Fin.rev];omega

inductive Gate where
  | constant (b:Bool)
  | unary (f:Bool→Bool) (a:ℕ)
  | binary (f:Bool→Bool→Bool) (a b:ℕ)

def encode : Op (Fin w) k→Gate
  | .constant b=>.constant b
  | .unary f a=>.unary f (address a)
  | .binary f a b=>.binary f (address a) (address b)
def Gate.reduce :Gate→Gate
  | .binary f a b=>if a=b then .unary (fun x=>f x x) a else .binary f a b
  | g=>g
theorem normalize (g:Op (Fin w) k):(encode g).reduce=encode (tidy g):=by
  cases g with
  | constant b=>rfl
  | unary f a=>rfl
  | binary f a b=>
    by_cases eq:a=b
    · subst b;simp [Gate.reduce,encode,tidy]
    · simp [Gate.reduce,encode,tidy,eq,show address a≠address b from fun h=>eq (injective h)]

def Gate.rows (dest:ℕ):Gate→CNF ℕ
  | .constant b=>[[(dest,b)]]
  | .unary f i=>[false,true].map fun u=>[(i,!u),(dest,f u)]
  | .binary f i j=>[(false,false),(false,true),(true,false),(true,true)].map fun u=>[(i,!u.1),(j,!u.2),(dest,f u.1 u.2)]
theorem numbered (g:Op (Fin w) k):rename address (clauses g)=(encode g).rows (w+k):=by
  cases g <;>simp [rename,clauses,Gate.rows,encode,same,current]

def code:{k:ℕ}→Program (Op (Fin w)) k→List Gate
  | _,.empty=>[]
  | _,.push p g=>code p++[encode g]
theorem code_length (p:Program (Op (Fin w)) k):(code p).length=k:=by
  induction p with
  | empty=>rfl
  | push p g ih=>simp [code,ih]

def printRows (at_:ℕ):List Gate→CNF ℕ
  | []=>[]
  | g::rest=>g.reduce.rows at_++printRows (at_+1) rest
theorem append (A:List Gate) (B:List Gate) (h:ℕ):printRows h (A++B)=printRows h A++printRows (h+A.length) B:=by
  induction A generalizing h with
  | nil=>simp [printRows]
  | cons a A ih=>simp only [List.cons_append,printRows,ih,List.append_assoc,List.length_cons,show h+1+A.length=h+(A.length+1) by omega]
theorem lift_formula (F:CNF (Wire (Fin w) k)):rename address (rename lift F)=rename address F:=by
  simp only [rename,List.map_map];apply List.map_congr_left;intro C _;simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left;intro q _;exact Prod.ext (same q.1) rfl

theorem printed_base (p:Program (Op (Fin w)) k):printRows w (code p)=rename address (base (clean p)):=by
  induction p with
  | empty=>rfl
  | push p g ih=>
    rw [code,append,code_length,ih];simp only [printRows,List.append_nil,normalize,clean,base]
    rw [show ∀(A B:CNF (Wire (Fin w) (_+1))),rename address (A++B)=rename address A++rename address B from fun A B=>List.map_append ..,lift_formula,numbered]

end Paper7.NativeHardPins.RAM
#print axioms Paper7.NativeHardPins.RAM.printed_base

