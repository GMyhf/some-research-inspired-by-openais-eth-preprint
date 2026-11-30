import Paper7.CircuitEncodingFields
import Mathlib.Data.Nat.Log

/-! A self-delimiting actual bit file. The initial run of ones specifies
the common pointer width B. The next two B-bit fields give the primary
input count and gate count. The gate records are newest first and the
selected output address is the final B-bit field. -/

namespace Paper7.CircuitEncoding.Code
open SharedCircuit

def block (B : ℕ) : {n : ℕ} → Program (Op (Fin w)) n → List Bool
  | _,.empty => []
  | _,.push p g => put B g++block B p

theorem block_length (B : ℕ) (p : Program (Op (Fin w)) n) : (block B p).length=n*(6+2*B) := by
  induction p with
  | empty => simp [block]
  | push p g ih => simp only [block,List.length_append,put_length,ih,Nat.succ_mul]; omega

def readBlock (w B : ℕ) : (n : ℕ) → List Bool → Option (Program (Op (Fin w)) n × List Bool)
  | 0,s => some (.empty,s)
  | n+1,s => do
    let g ← readGate w n B s
    let p ← readBlock w B n g.2
    return (.push p.1 g.1,p.2)

theorem block_roundtrip (B : ℕ) (p : Program (Op (Fin w)) n) (cap : w+n≤2^B) (s : List Bool) :
    readBlock w B n (block B p++s)=some (p,s) := by
  induction p with
  | empty => rfl
  | @push n p g ih =>
    have prev : w+n≤2^B := by omega
    simp [readBlock,block,List.append_assoc,gate_roundtrip B prev,ih prev]

def width (w g : ℕ) := (w+g+2).log2+1

theorem room (w g : ℕ) : w+g+2<2^(width w g) := Nat.lt_log2_self

def write (c : Circuit (Fin w)) : List Bool :=
  let B := width w c.gates
  List.replicate B true++[false]++field B w++field B c.gates++block B c.table++field B (address c.output)

theorem size (c : Circuit (Fin w)) :
    (write c).length=c.gates*(6+2*width w c.gates)+4*width w c.gates+1 := by
  simp only [write,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    field_length,block_length]
  omega

def readUnary : List Bool → Option (ℕ×List Bool)
  | [] => none
  | false::s => some (0,s)
  | true::s => do
    let r ← readUnary s
    return (r.1+1,r.2)

theorem unary_ok (k : ℕ) (s : List Bool) : readUnary (List.replicate k true++false::s)=some (k,s) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,readUnary,ih]

abbrev Packed := (w : ℕ) × Circuit (Fin w)

def parse (bits : List Bool) : Option (Packed×List Bool) := do
  let u ← readUnary bits
  let a ← readNumber u.1 u.2
  let g ← readNumber u.1 a.2
  let p ← readBlock a.1 u.1 g.1 g.2
  let o ← readNumber u.1 p.2
  let j ← wire a.1 g.1 o.1
  return (⟨a.1,⟨g.1,p.1,j⟩⟩,o.2)

def read (bits : List Bool) : Option Packed := do
  let (c,tail) ← parse bits
  if tail.isEmpty then return c else none

theorem parse_exact (c : Circuit (Fin w)) (s : List Bool) : parse (write c++s)=some (⟨w,c⟩,s) := by
  let B := width w c.gates
  have fit : w+c.gates+2<2^B := room ..
  have wfit : w<2^B := by omega
  have gfit : c.gates<2^B := by omega
  have wires : w+c.gates≤2^B := by omega
  have out := (address_lt c.output).trans_le wires
  have shape : write c++s=List.replicate B true++false::(field B w++(field B c.gates++
      (block B c.table++(field B (address c.output)++s)))) := by simp [write,B,List.append_assoc]
  unfold parse
  rw [shape,unary_ok]
  simp [read_field _ _ wfit,read_field _ _ gfit,block_roundtrip B c.table wires,read_field _ _ out,wire_address]

theorem read_exact (c : Circuit (Fin w)) : read (write c)=some ⟨w,c⟩ := by
  have h := parse_exact c []
  rw [List.append_nil] at h
  simp [read,h]

end Paper7.CircuitEncoding.Code
#print axioms Paper7.CircuitEncoding.Code.read_exact
#print axioms Paper7.CircuitEncoding.Code.size
