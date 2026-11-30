import Paper7.WordClassRawFiles

/-! Each serialized opcode acts on expressly numbered bits in the current
register bank. Division exports its validity bit, one-hot loss tag and the
representative of the quotient. Explicit Boolean rows encode a charged
extension or any control computation. -/

namespace Paper7.WordClass

open WordSimulation WordSimulation.Division
open scoped BigOperators

inductive Opcode where
  | copy | truth | literal | add | sub | mul | compare | resize | inverse | divide
  deriving DecidableEq

def tag : ℕ → Opcode
  | 0 => .copy | 1 => .truth | 2 => .literal | 3 => .add | 4 => .sub
  | 5 => .mul | 6 => .compare | 7 => .resize | 8 => .inverse | _ => .divide

def ref (n j : ℕ) (positive : 0<n) : Fin n := if h:j<n then ⟨j,h⟩ else ⟨0,positive⟩

def wires (positive : 0<n) (ls : List ℕ) (w : ℕ) : Vector (Fin n) w :=
  Vector.ofFn fun i => ref n (ls[i.val]?.getD 0) positive

def selection (data : BitStream.Tape) (a b : Bool) := data[2*a.toNat+b.toNat]?.getD false

def wire (P : ℕ) (q : ℕ) (f : Fin q → I) : Native P I (Fin q) :=
  .wire ⟨q,Equiv.refl _,Vector.ofFn f⟩

@[simp] theorem wire_value (P q : ℕ) (f : Fin q → I) (a : I→Bool) (i : Fin q) :
    (wire P q f).run a i=a (f i) := by simp [wire,Native.run,WireTable.get]

def divisionPort (w : ℕ) (i : Fin (1+w+w)) : ResultPort w :=
  if z:i.val=0 then .valid else if h:i.val≤w then .loss ⟨i.val-1,by omega⟩
  else .value ⟨i.val-(w+1),by have h' := i.isLt; omega⟩

theorem divisions (w : ℕ) : divisionPort w ⟨0,by omega⟩ = .valid ∧
    (∀i : Fin w,divisionPort w ⟨i.val+1,by have h:=i.isLt;omega⟩ = .loss i) ∧
    ∀i : Fin w,divisionPort w ⟨w+i.val+1,by have h:=i.isLt;omega⟩ = .value i := by
  refine ⟨rfl,?_,?_⟩
  · intro i; simp [divisionPort,Nat.succ_le_of_lt i.isLt]
  · intro i
    have extra : ¬ w+i.val+1≤w := by omega
    simp [divisionPort,extra]

def arity (o : Opcode) (w k : ℕ) :=
  match o with
  | .truth | .compare => 1
  | .resize => k
  | .divide => 1+w+w
  | _ => w

def nativeRow (P : ℕ) (positive : 0<n) (d : OpRow) (o : Opcode) :
    Native P (Fin n) (Fin (arity o (min d.width P) (min d.targetWidth P))) :=
  let w := min d.width P
  let k := min d.targetWidth P
  let h : w≤P := min_le_right ..
  let hk : k≤P := min_le_right ..
  let left := wires positive d.left w
  let right := wires positive d.right w
  match o with
  | .copy => wire P w (pin left)
  | .truth => .seq (.binary (selection d.literal) (ref n (d.left[0]?.getD 0) positive)
      (ref n (d.right[0]?.getD 0) positive)) (wire P 1 (fun _=>()))
  | .literal => .literal h (bitWord fun i => d.literal[i.val]?.getD false)
  | .add => .arith h .add left right
  | .sub => .arith h .sub left right
  | .mul => .arith h .mul left right
  | .compare => .seq (.cmp h left right) (wire P 1 (fun _=>()))
  | .resize => .resize h hk left
  | .inverse => .inverse h left
  | .divide => .seq (.divide h left right) (wire P _ (divisionPort w))

def rowValue (P : ℕ) (positive : 0<n) (d : OpRow) (o : Opcode) (a : Fin n → Bool) :
    Fin (arity o (min d.width P) (min d.targetWidth P))→Bool :=
  let w := min d.width P
  let k := min d.targetWidth P
  let x := a ∘ pin (wires positive d.left w)
  let y := a ∘ pin (wires positive d.right w)
  match o with
  | .copy => x
  | .truth => fun _ => selection d.literal (a (ref n (d.left[0]?.getD 0) positive)) (a (ref n (d.right[0]?.getD 0) positive))
  | .literal => bits (bitWord fun i : Fin w => d.literal[i.val]?.getD false)
  | .add => bits (bitWord x+bitWord y)
  | .sub => bits (bitWord x-bitWord y)
  | .mul => bits (bitWord x*bitWord y)
  | .compare => fun _ => BitVec.ult (bitWord x) (bitWord y)
  | .resize => bits ((bitWord x).setWidth k)
  | .inverse => bits (newtonValue (bitWord x) (Nat.clog 2 w))
  | .divide => fun i => Extra.divisionValue x y (divisionPort w i)

theorem row_correct (P : ℕ) (positive : 0<n) (d : OpRow) (o : Opcode) (a : Fin n → Bool) :
    (nativeRow P positive d o).run a=rowValue P positive d o a := by
  cases o <;> funext i <;> simp [nativeRow,rowValue,Native.run,wire,WireTable.get,RingOp.eval] <;> rfl

end Paper7.WordClass
#print axioms Paper7.WordClass.row_correct
#print axioms Paper7.WordClass.divisions
