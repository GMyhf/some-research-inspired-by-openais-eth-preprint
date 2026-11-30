import Paper7.CircuitOracleBranching

/-! Tagged, self-delimiting full descriptions of a clocked binary
nondeterministic oracle machine, the input, and an optional count
digit. Fixed machines add only a constant to decision payloads. -/

namespace Paper7.CircuitLanguages.Relativized
namespace Payload

abbrev Program := (q : ℕ)×(k : ℕ)×Branching q k×ℕ
def clock (m : Program) (n : ℕ) := (n+2)^m.2.2.2

structure Request where
  machine : ℕ
  digit : Option ℕ
  x : Word
  deriving DecidableEq

def Request.word (r : Request) : Word :=
  match r.digit with
  | none => false::(Fields.natField r.machine++r.x)
  | some j => true::(Fields.natField r.machine++(Fields.natField j++r.x))

def parse : Word→Option Request
  | [] => none
  | false::tail => do
    let (m,x) ← Fields.readNat tail
    return ⟨m,none,x⟩
  | true::tail => do
    let (m,t) ← Fields.readNat tail
    let (j,x) ← Fields.readNat t
    return ⟨m,some j,x⟩

theorem parse_word (r : Request) : parse r.word=some r := by
  obtain ⟨m,d,x⟩ := r
  cases d <;> simp [Request.word,parse,Fields.read_field]

def load (z : Word) : Option (Program×Request) := do
  let r ← parse z
  if r.word≠z then none else
    let m ← Encodable.decode (α:=Program) r.machine
    return (m,r)

def request (m : Program) (d : Option ℕ) (x : Word) : Request := ⟨Encodable.encode m,d,x⟩

theorem loaded (m : Program) (d : Option ℕ) (x : Word) :
    load (request m d x).word=some (m,request m d x) := by
  generalize h : request m d x=r
  have code : r.machine=Encodable.encode m := congrArg Request.machine h.symm
  rw [load,parse_word]
  change (if r.word≠r.word then none else (Encodable.decode (α:=Program) r.machine).bind (fun p => some (p,r)))=_
  rw [if_neg (not_not_intro rfl),code,Encodable.encodek]
  rfl

theorem decision_size (m : Program) (x : Word) :
    (request m none x).word.length=x.length+(2*Fields.width (Encodable.encode m)+2) := by
  simp [request,Request.word,Fields.field_size]
  omega

theorem count_size (m : Program) (j : ℕ) (x : Word) :
    (request m (some j) x).word.length=x.length+(2*Fields.width (Encodable.encode m)+2)+(2*Fields.width j+1) := by
  simp [request,Request.word,Fields.field_size]
  omega

def work (z : Word) := match load z with
  | none => 0
  | some (m,r) => clock m r.x.length

def pad (growth : ℕ→ℕ) (z : Word) := 2*z.length+2+work z+growth z.length

def select (d : Option ℕ) (n : ℕ) : Bool := match d with
  | none => n != 0
  | some j => n.testBit j

end Payload
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.Payload.loaded
#print axioms Paper7.CircuitLanguages.Relativized.Payload.count_size
