import Paper7.CircuitEncodingSource
import Paper7.FiniteThreshold

/-! Common-width binary address fields and six gate-table header bits.
The two pointer fields occupy the same physical width in every record.
Arbitrary unary and binary gates write their complete truth tables. -/

namespace Paper7.CircuitEncoding.Code
open SharedCircuit FiniteThreshold

def field (B a : ℕ) := List.ofFn (digits B a)

theorem field_length (B a : ℕ) : (field B a).length=B := List.length_ofFn

def readBits : (B : ℕ) → List Bool → Option ((Fin B→Bool)×List Bool)
  | 0,s => some (Fin.elim0,s)
  | _+1,[] => none
  | b+1,h::s => do
    let r ← readBits b s
    return (Fin.cons h r.1,r.2)

theorem readBits_ofFn (B : ℕ) (x : Fin B→Bool) (s : List Bool) :
    readBits B (List.ofFn x++s)=some (x,s) := by
  induction B with
  | zero => simp only [List.ofFn_zero,List.nil_append,readBits]; congr; exact funext (fun i => i.elim0)
  | succ b ih =>
    rw [List.ofFn_succ,List.cons_append,readBits,ih]
    have eq : Fin.cons (x 0) (fun i => x i.succ)=x := by funext j; exact Fin.cases rfl (fun _ => rfl) j
    change some (Fin.cons (x 0) (fun i => x i.succ),s)=some (x,s)
    rw [eq]

def readNumber (B : ℕ) (s : List Bool) : Option (ℕ×List Bool) := do
  let r ← readBits B s
  return (number r.1,r.2)

theorem read_field (B a : ℕ) (cap : a<2^B) (s : List Bool) :
    readNumber B (field B a++s)=some (a,s) := by simp [readNumber,field,readBits_ofFn,number_digits _ _ cap]

def address : Wire (Fin w) n → ℕ
  | .inl i => i.val
  | .inr j => w+j.val

theorem address_lt (v : Wire (Fin w) n) : address v<w+n := by
  cases v with
  | inl i => exact i.isLt.trans_le (Nat.le_add_right _ _)
  | inr j => exact Nat.add_lt_add_left j.isLt _

def wire (w n k : ℕ) : Option (Wire (Fin w) n) :=
  if h : k<w then some (.inl ⟨k,h⟩) else
    if g : k-w<n then some (.inr ⟨k-w,g⟩) else none

theorem wire_address (v : Wire (Fin w) n) : wire w n (address v)=some v := by
  cases v with
  | inl i => simp [wire,address,i.isLt]
  | inr j => simp [wire,address,j.isLt]

def put (B : ℕ) : Op (Fin w) n → List Bool
  | .constant b => [false,false,b,false,false,false]++field B 0++field B 0
  | .unary f a => [false,true,f false,f true,false,false]++field B (address a)++field B 0
  | .binary f a b => [true,false,f false false,f false true,f true false,f true true]++
    field B (address a)++field B (address b)

theorem put_length (B : ℕ) (g : Op (Fin w) n) : (put B g).length=6+2*B := by
  cases g <;> simp [put,field_length] <;> omega

def build (w n : ℕ) (t u a b c d : Bool) (i j : ℕ) : Option (Op (Fin w) n) :=
  match t,u with
  | false,false => some (.constant a)
  | false,true => do
    let v ← wire w n i
    return .unary (fun x => if x then b else a) v
  | true,false => do
    let v ← wire w n i
    let z ← wire w n j
    return .binary (fun x y => if x then (if y then d else c) else (if y then b else a)) v z
  | true,true => none

def readGate (w n B : ℕ) : List Bool → Option (Op (Fin w) n × List Bool)
  | t::u::a::b::c::d::s => do
    let x ← readNumber B s
    let y ← readNumber B x.2
    let g ← build w n t u a b c d x.1 y.1
    return (g,y.2)
  | _ => none

theorem unary_truth (f : Bool→Bool) : (fun b => if b then f true else f false)=f := by
  funext b
  cases b <;> rfl

theorem binary_truth (f : Bool→Bool→Bool) :
    (fun x y => if x then (if y then f true true else f true false)
      else (if y then f false true else f false false))=f := by
  funext x y
  cases x <;> cases y <;> rfl

theorem gate_roundtrip (B : ℕ) (cap : w+n≤2^B) (g : Op (Fin w) n) (s : List Bool) :
    readGate w n B (put B g++s)=some (g,s) := by
  have zero : 0<2^B := Nat.two_pow_pos _
  have bound (a : Wire (Fin w) n) := (address_lt a).trans_le cap
  cases g <;> simp [put,List.append_assoc,readGate,read_field _ _ zero,read_field _ _ (bound _),
    build,wire_address,unary_truth,binary_truth]

end Paper7.CircuitEncoding.Code
#print axioms Paper7.CircuitEncoding.Code.gate_roundtrip
