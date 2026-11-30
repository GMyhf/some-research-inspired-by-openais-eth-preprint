import Paper7.CircuitOracleGate

/-! Actual bit files with ordered arguments for every oracle gate.
Constants occupy two bits; a referenced primary or intermediate wire
occupies a tag and one full fixed-width pointer. -/

namespace Paper7.CircuitLanguages.Relativized.Gates.File
open SharedCircuit

def arg (B : ℕ) : Arg w n→Word
  | .inl b => [false,b]
  | .inr a => true::CircuitEncoding.Code.field B (CircuitEncoding.Code.address a)

def readArg (w n B : ℕ) : Word→Option (Arg w n×Word)
  | false::b::tail => some (.inl b,tail)
  | true::s => do
    let (v,rest) ← CircuitEncoding.Code.readNumber B s
    let a ← CircuitEncoding.Code.wire w n v
    return (.inr a,rest)
  | _ => none

theorem arg_exact (B : ℕ) (cap : w+n≤2^B) (a : Arg w n) (t : Word) :
    readArg w n B (arg B a++t)=some (a,t) := by
  cases a with
  | inl => rfl
  | inr j => simp [arg,readArg,CircuitEncoding.Code.read_field _ _ ((CircuitEncoding.Code.address_lt j).trans_le cap),CircuitEncoding.Code.wire_address]

def readArgs (w n B : ℕ) : ℕ→Word→Option (List (Arg w n)×Word)
  | 0,s => some ([],s)
  | c+1,s => do
    let (a,t) ← readArg w n B s
    let (more,u) ← readArgs w n B c t
    return (a::more,u)

theorem args_exact (B : ℕ) (cap : w+n≤2^B) (p : List (Arg w n)) (t : Word) :
    readArgs w n B p.length (p.flatMap (arg B)++t)=some (p,t) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [readArgs,List.append_assoc,arg_exact B cap,ih]

def gate (B : ℕ) : Op w n→Word
  | .ordinary g => false::CircuitEncoding.Code.put B g
  | .ask ps => true::(Fields.unary ps.length++ps.flatMap (arg B))

def readGate (w n B : ℕ) : Word→Option (Op w n×Word)
  | [] => none
  | false::s => do
    let (g,t) ← CircuitEncoding.Code.readGate w n B s
    return (.ordinary g,t)
  | true::s => do
    let (k,t) ← CircuitEncoding.Code.readUnary s
    let (ps,u) ← readArgs w n B k t
    return (.ask ps,u)

theorem gate_exact (B : ℕ) (cap : w+n≤2^B) (g : Op w n) (t : Word) :
    readGate w n B (gate B g++t)=some (g,t) := by
  cases g with
  | ordinary op => simp [gate,readGate,CircuitEncoding.Code.gate_roundtrip B cap]
  | ask ps => simp [gate,readGate,List.append_assoc,Fields.read_unary,args_exact B cap]

def records (B : ℕ) : {n : ℕ}→Program (Op w) n→Word
  | _,.empty => []
  | _,.push p g => gate B g++records B p

def readRecords (w B : ℕ) : (n : ℕ)→Word→Option (Program (Op w) n×Word)
  | 0,s => some (.empty,s)
  | n+1,s => do
    let (g,t) ← readGate w n B s
    let (p,u) ← readRecords w B n t
    return (.push p g,u)

theorem records_exact (B : ℕ) (cap : w+n≤2^B) (p : Program (Op w) n) (t : Word) :
    readRecords w B n (records B p++t)=some (p,t) := by
  induction p with
  | empty => rfl
  | @push n p g ih =>
    have prev : w+n≤2^B := by omega
    simp [records,readRecords,List.append_assoc,gate_exact B prev,ih prev]

def write (c : Circuit w) : Word :=
  let B := CircuitEncoding.Code.width w c.gates
  Fields.unary B++(CircuitEncoding.Code.field B w++(CircuitEncoding.Code.field B c.gates++(records B c.table++CircuitEncoding.Code.field B (CircuitEncoding.Code.address c.output))))

abbrev Packed := (w : ℕ)×Circuit w

def parse (s : Word) : Option (Packed×Word) := do
  let (B,t) ← CircuitEncoding.Code.readUnary s
  let (w,u) ← CircuitEncoding.Code.readNumber B t
  let (n,v) ← CircuitEncoding.Code.readNumber B u
  let (p,a) ← readRecords w B n v
  let (j,r) ← CircuitEncoding.Code.readNumber B a
  let out ← CircuitEncoding.Code.wire w n j
  return (⟨w,⟨n,p,out⟩⟩,r)

def read (s : Word) : Option Packed := do
  let (c,t) ← parse s
  if t.isEmpty then some c else none

theorem parse_exact (c : Circuit w) (s : Word) : parse (write c++s)=some (⟨w,c⟩,s) := by
  let B := CircuitEncoding.Code.width w c.gates
  have fit : w+c.gates+2<2^B := CircuitEncoding.Code.room ..
  have a : w<2^B := by omega
  have b : c.gates<2^B := by omega
  have h : w+c.gates≤2^B := by omega
  have j := (CircuitEncoding.Code.address_lt c.output).trans_le h
  simp only [write,List.append_assoc,parse,Fields.read_unary]
  simp [B] at a b h j
  simp [CircuitEncoding.Code.read_field _ _ a,CircuitEncoding.Code.read_field _ _ b,records_exact _ h,CircuitEncoding.Code.read_field _ _ j,CircuitEncoding.Code.wire_address]

theorem read_exact (c : Circuit w) : read (write c)=some ⟨w,c⟩ := by
  have found := parse_exact c []
  rw [List.append_nil] at found
  simp [read,found]

end Paper7.CircuitLanguages.Relativized.Gates.File
#print axioms Paper7.CircuitLanguages.Relativized.Gates.File.read_exact
