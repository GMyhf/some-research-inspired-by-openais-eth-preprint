import Paper7.DNNFOriginalRecordMachine

/-! Public tree grammar. A finite-control stack pass reads one prefix
branch/leaf bit at a time and emits the original nodes in postorder. Its
left/right stack markers are maintained in physical stack positions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
open OrdinarySource WordSimulation.MultiTape

def preorder : Shape V→List Bool
  | .bag _=>[false] | .attach l r=>true::(preorder l++preorder r)

def postorder : Shape V→List Bool
  | .bag _=>[false] | .attach l r=>postorder l++postorder r++[true]

def phaseCost : Shape V→ℕ | .bag _=>1 | .attach l r=>phaseCost l+phaseCost r+4

def bitsAt (bs : List Bool) (z : ℤ) : Bool := if z<0 then false else bs[z.toNat]?.getD false

theorem bits_snoc (bs : List Bool) (b : Bool) (z : ℤ) :
    bitsAt (bs++[b]) z=if z=(bs.length:ℤ) then b else bitsAt bs z := by
  by_cases h : z<0
  · have ne : z≠(bs.length:ℤ):=by omega
    simp [bitsAt,h,ne]
  · by_cases e : z=(bs.length:ℤ)
    · subst z;simp [bitsAt]
    · by_cases lt : z.toNat<bs.length
      · simp [bitsAt,h,e,List.getElem?_append_left lt]
      · have hi : (bs++[b]).length≤z.toNat:=by simp;omega
        simp [bitsAt,h,e,List.getElem?_eq_none hi,List.getElem?_eq_none (by omega : bs.length≤z.toNat)]

def bank : List Bool→ℤ→Option Bool
  | []=>fun _=>none
  | b::bs=>Function.update (bank bs) ((bs.length+1:ℕ):ℤ) (some b)

theorem bank_above (bs : List Bool) (z : ℤ) (h : (bs.length:ℤ)<z) : bank bs z=none := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    have low : (bs.length:ℤ)<z:=by simp at h;omega
    have ne : z≠((bs.length+1:ℕ):ℤ):=by simp at h;omega
    simp only [bank,Function.update_of_ne ne,ih low]

theorem bank_last (b : Bool) (bs : List Bool) : bank (b::bs) (b::bs).length=some b := by simp [bank]

theorem bank_pop (b : Bool) (bs : List Bool) :
    Function.update (bank (b::bs)) ((bs.length+1:ℕ):ℤ) none=bank bs := by
  funext z
  by_cases e : z=((bs.length+1:ℕ):ℤ)
  · rw [e,Function.update_self,bank_above _ _ (by omega)]
  · simp only [bank,Function.update_of_ne e]

theorem bank_flip (b c : Bool) (bs : List Bool) :
    Function.update (bank (b::bs)) ((bs.length+1:ℕ):ℤ) (some c)=bank (c::bs) := by
  simp [bank,Function.update_idem]

inductive Mode where | scan | push | close | stop
  deriving DecidableEq

structure State where
  mode : Mode
  pc : ℤ
  stack : List Bool
  out : List Bool

def head (s : State) : ℤ := if s.mode=.push then s.stack.length+1 else s.stack.length

def next (s : State) (bit : Bool) : State :=
  match s.mode with
  | .scan=>if bit then {s with mode:=.push,pc:=s.pc+1} else {s with mode:=.close,pc:=s.pc+1,out:=s.out++[false]}
  | .push=>{s with mode:=.scan,stack:=false::s.stack}
  | .stop=>s
  | .close=>match s.stack with
    | []=>{s with mode:=.stop}
    | false::bs=>{s with mode:=.scan,stack:=true::bs}
    | true::bs=>{s with stack:=bs,out:=s.out++[true]}

structure Effects where
  mode : Mode
  consume : Bool
  dir : Fin 3
  mark : Option (Option Bool)
  emit : Option Bool

def effects : Mode→Bool→Option Bool→Effects
  | .scan,true,_=>⟨.push,true,2,none,none⟩
  | .scan,false,_=>⟨.close,true,1,none,some false⟩
  | .push,_,_=>⟨.scan,false,1,some (some false),none⟩
  | .close,_,none=>⟨.stop,false,1,none,none⟩
  | .close,_,some false=>⟨.scan,false,1,some (some true),none⟩
  | .close,_,some true=>⟨.close,false,0,some none,some true⟩
  | .stop,_,_=>⟨.stop,false,1,none,none⟩

def slot (x : Option Bool) : Fin 2→Bool := ![x.isSome,x.getD false]
def digit (x : Bool) : Fin 2→Bool := ![x,false]
def marks : Mode→Fin 2→Bool
  | .scan=>![false,false] | .push=>![false,true] | .close=>![true,false] | .stop=>![true,true]

def modeOf (a b : Bool) := if a then if b then Mode.stop else .close else if b then .push else .scan

theorem mode_marks (k : Mode) : modeOf (marks k 0) (marks k 1)=k := by cases k <;> rfl

def cellOf (a b : Bool) : Option Bool := if a then some b else none

theorem cell_slot (z : Option Bool) : cellOf (slot z 0) (slot z 1)=z := by cases z <;> rfl

def logical (f : ℤ→Bool) (s : State) : Config 2 3 2 :=
  ⟨marks s.mode,![s.pc,head s,s.out.length],fun i z=>![digit (f z),slot (bank s.stack z),digit (bitsAt s.out z)] i⟩

def reads (v : Query 2 3 2→Bool) : Effects :=
  effects (modeOf (v (.inl 0)) (v (.inl 1))) (v (.inr (0,0))) (cellOf (v (.inr (1,0))) (v (.inr (1,1))))

def signal (b : Bool) : Fin 3 := if b then 2 else 1

def command (v : Query 2 3 2→Bool) : Action 2 3 2 :=
  let r:=reads v
  ⟨marks r.mode,fun i=>![(fun j=>v (.inr (0,j))),r.mark.elim (fun j=>v (.inr (1,j))) slot,
    r.emit.elim (fun j=>v (.inr (2,j))) digit] i,![signal r.consume,r.dir,signal r.emit.isSome]⟩

def machine : Machine 2 3 2 := ⟨Vector.ofFn (fun i=>some (command (decodeKey i)))⟩

theorem reads_at (f : ℤ→Bool) (s : State) :
    reads (read (logical f s))=effects s.mode (f s.pc) (bank s.stack (head s)) := by
  change effects (modeOf (marks s.mode 0) (marks s.mode 1)) (f s.pc) (cellOf (slot _ 0) (slot _ 1))=_
  rw [mode_marks,cell_slot]
  rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.reads_at
