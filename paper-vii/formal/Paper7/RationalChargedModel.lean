import Paper7.RationalCircuit

/-! A rational shared DAG whose size counts exactly the binary scalar
operations. Input and constant leaves are free and may be reused. The
compiler charges their actual register occurrences explicitly. -/
namespace Paper7.RationalCharged
open SharedCircuit
open scoped Classical

inductive Wire (I F:Type*) (n:ℕ) where
  | input (i:I)
  | constant (c:F)
  | ref (i:Fin n)

inductive Op where | add | sub | mul | div

structure Node (I F:Type*) (n:ℕ) where
  op:Op
  left:Wire I F n
  right:Wire I F n

variable {I F:Type*}

def Wire.value {n:ℕ} (x:I→F) (v:Fin n→F):Wire I F n→F
  | .input i=>x i
  | .constant c=>c
  | .ref i=>v i

noncomputable def Op.value [Field F] (a b:F):Op→Option F
  | .add=>some (a+b)
  | .sub=>some (a-b)
  | .mul=>some (a*b)
  | .div=>if b=0 then none else some (a/b)

noncomputable def Node.value [Field F] {n:ℕ} (x:I→F) (v:Fin n→F) (g:Node I F n):Option F:=
  g.op.value (g.left.value x v) (g.right.value x v)

noncomputable def evaluate [Field F] (x:I→F):{n:ℕ}→Program (Node I F) n→Option (Fin n→F)
  | _,.empty=>some Fin.elim0
  | _,.push p g=>do
      let old←evaluate x p
      let next←g.value x old
      pure (Fin.cases next old)

def Wire.read [Zero F] {n m:ℕ}:Wire I F n→RationalCircuit.Gate I F m
  | .input i=>.input i
  | .constant c=>.constant c
  | .ref _=>.constant 0

def Wire.port {n m:ℕ} (keep:Fin n→Fin m):Wire I F n→Fin (m+1)
  | .input _=>0
  | .constant _=>0
  | .ref i=>(keep i).succ

def Op.gate {n:ℕ} (a b:Fin n):Op→RationalCircuit.Gate I F n
  | .add=>.add a b
  | .sub=>.sub a b
  | .mul=>.mul a b
  | .div=>.div a b

structure Pack (I F:Type*) (n:ℕ) where
  size:ℕ
  body:Program (RationalCircuit.Gate I F) size
  keep:Fin n→Fin size

def step [Zero F] {n:ℕ} (P:Pack I F n) (g:Node I F n):Pack I F (n+1):=
  let a:=P.body.push g.left.read
  let b:=a.push g.right.read
  let i:=(g.left.port P.keep).succ
  let j:=g.right.port (fun k=>(P.keep k).succ)
  ⟨P.size+3,b.push (g.op.gate i j),Fin.cases 0 (fun k=>(P.keep k).succ.succ.succ)⟩

def compile [Zero F]:{n:ℕ}→Program (Node I F) n→Pack I F n
  | _,.empty=>⟨0,.empty,Fin.elim0⟩
  | _,.push p g=>step (compile p) g

theorem compile_size [Zero F] {n:ℕ} (p:Program (Node I F) n):(compile p).size=3*n:=by
  induction p with
  | empty=>rfl
  | push p g ih=>change (compile p).size+3=_;omega

structure Trace (I F:Type*) where
  cost:ℕ
  body:Program (Node I F) cost
  output:Wire I F cost

noncomputable def Trace.run [Field F] (t:Trace I F) (x:I→F):Option F:=
  (evaluate x t.body).map (fun v=>t.output.value x v)

def Trace.compiled [Zero F] (t:Trace I F):RationalCircuit.Trace I F:=
  let c:=compile t.body
  ⟨c.size+1,c.body.push t.output.read,t.output.port c.keep⟩

theorem Trace.compiled_cost [Zero F] (t:Trace I F):t.compiled.length=3*t.cost+1:=by
  change (compile t.body).size+1=_
  rw [compile_size]

end Paper7.RationalCharged
#print axioms Paper7.RationalCharged.Trace.compiled_cost
