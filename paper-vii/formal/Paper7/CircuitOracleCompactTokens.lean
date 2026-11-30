import Paper7.CircuitOracleCompactCount
import Paper7.CircuitOracleCircuitDigitField

/-! The original file's byte boundaries distinguish a real zero
address from an unused all-zero operand in a constant or unary gate.
Represent a field by its actual bits, retaining leading zeroes. -/
namespace Paper7.CircuitLanguages.Relativized.Gates.CompactFile
open SharedCircuit

inductive Token where
  | literal (bits : Word) | pointer (bits : Word) | unused (bits : Word)
  deriving DecidableEq

def Token.bytes : Token→Word | .literal v | .pointer v | .unused v=>v
def Token.field : Token→Option Word | .pointer v=>some v | _=>none
def ptr (B : ℕ) (v : CircuitEncoding.Wire (Fin w) n):Token:=.pointer (CircuitEncoding.Code.field B (CircuitEncoding.Code.address v))
def zero (B : ℕ):Token:=.unused (CircuitEncoding.Code.field B 0)
def arg (B : ℕ):Arg w n→List Token
  | .inl b=>[.literal [false,b]]
  | .inr v=>[.literal [true],ptr B v]
def ordinary (B : ℕ):CircuitEncoding.Op (Fin w) n→List Token
  | .constant b=>[.literal [false,false,false,b,false,false,false],zero B,zero B]
  | .unary f v=>[.literal [false,false,true,f false,f true,false,false],ptr B v,zero B]
  | .binary f v u=>[.literal [false,true,false,f false false,f false true,f true false,f true true],ptr B v,ptr B u]
def gate (B : ℕ):Op w n→List Token
  | .ordinary g=>ordinary B g
  | .ask ports=>.literal (true::Fields.unary ports.length)::ports.flatMap (arg B)
def groups (B : ℕ):{n : ℕ}→Program (Op w) n→List (List Token)
  | _,.empty=>[]
  | _,.push p g=>gate B g::groups B p

theorem arg_bytes (B : ℕ) (p : Arg w n):(arg B p).flatMap Token.bytes=File.arg B p:=by cases p <;>simp [arg,File.arg,ptr,Token.bytes]
theorem gate_bytes (B : ℕ) (g : Op w n):(gate B g).flatMap Token.bytes=File.gate B g:=by
  cases g with
  | ordinary g=>cases g <;>simp [gate,ordinary,File.gate,CircuitEncoding.Code.put,ptr,zero,Token.bytes]
  | ask ports=>
    change (true::Fields.unary ports.length)++(ports.flatMap (arg B)).flatMap Token.bytes=_
    rw [List.flatMap_assoc];simp only [File.gate,arg_bytes,List.cons_append]
theorem table_bytes (B : ℕ) (p : Program (Op w) n):((groups B p).flatten).flatMap Token.bytes=File.records B p:=by
  induction p with
  | empty=>rfl
  | push p g ih=>simp only [groups,List.flatten_cons,List.flatMap_append,gate_bytes,ih,File.records]

def readField (B : ℕ) (live : Bool) (xs : Word):Token×Word:=
  (if live then .pointer (xs.take B) else .unused (xs.take B),xs.drop B)
theorem read_field (B : ℕ) (bits rest : Word) (live : Bool) (len:bits.length=B):
    readField B live (bits++rest)=(if live then .pointer bits else .unused bits,rest):=by
  subst B;simp [readField]
def readArg (B : ℕ):Word→Option (List Token×Word)
  | false::b::rest=>some ([.literal [false,b]],rest)
  | true::s=>let q:=readField B true s;some ([.literal [true],q.1],q.2)
  | _=>none
theorem one_arg (B : ℕ) (v : Arg w n) (s : Word):readArg B (File.arg B v++s)=some (arg B v,s):=by
  cases v with
  | inl=>rfl
  | inr i=>
    change (let q:=readField B true (CircuitEncoding.Code.field B (CircuitEncoding.Code.address i)++s);some ([.literal [true],q.1],q.2))=_
    rw [read_field B _ _ true (CircuitEncoding.Code.field_length ..)];rfl
def readArgs (B : ℕ):ℕ→Word→Option (List Token×Word)
  | 0,s=>some ([],s)
  | n+1,s=>do
    let (a,t)←readArg B s
    let (more,u)←readArgs B n t
    return (a++more,u)
theorem all_args (B : ℕ) (vs : List (Arg w n)) (s : Word):
    readArgs B vs.length (vs.flatMap (File.arg B)++s)=some (vs.flatMap (arg B),s):=by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>simp [List.append_assoc,readArgs,one_arg,ih]

end Paper7.CircuitLanguages.Relativized.Gates.CompactFile
#print axioms Paper7.CircuitLanguages.Relativized.Gates.CompactFile.all_args

