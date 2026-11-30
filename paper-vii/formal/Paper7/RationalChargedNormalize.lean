import Paper7.RationalChargedModel

/-! Remove free input and scalar instructions from an arbitrary original
shared rational trace. Every old register becomes either a free leaf or
an already computed binary-operation register, preserving DAG sharing. -/
namespace Paper7.RationalCharged.Normalize
open SharedCircuit
variable {I A:Type*}

def shift {n:ℕ}:Wire I A n→Wire I A (n+1)
  | .input i=>.input i
  | .constant a=>.constant a
  | .ref j=>.ref j.succ

structure Registers (I A:Type*) (n:ℕ) where
  cost:ℕ
  body:Program (Node I A) cost
  wire:Fin n→Wire I A cost

def Registers.leaf {n:ℕ} (P:Registers I A n) (w:Wire I A P.cost):Registers I A (n+1):=
  ⟨P.cost,P.body,Fin.cases w P.wire⟩

def Registers.binary {n:ℕ} (P:Registers I A n) (op:Op) (i j:Fin n):Registers I A (n+1):=
  ⟨P.cost+1,P.body.push ⟨op,P.wire i,P.wire j⟩,Fin.cases (.ref 0) (fun k=>shift (P.wire k))⟩

def build:{n:ℕ}→Program (RationalCircuit.Gate I A) n→Registers I A n
  | _,.empty=>⟨0,.empty,Fin.elim0⟩
  | _,.push p (.input i)=>(build p).leaf (.input i)
  | _,.push p (.constant a)=>(build p).leaf (.constant a)
  | _,.push p (.add i j)=>(build p).binary .add i j
  | _,.push p (.sub i j)=>(build p).binary .sub i j
  | _,.push p (.mul i j)=>(build p).binary .mul i j
  | _,.push p (.div i j)=>(build p).binary .div i j

def charge {n:ℕ}:RationalCircuit.Gate I A n→ℕ
  | .input _=>0
  | .constant _=>0
  | _=>1

def cost:{n:ℕ}→Program (RationalCircuit.Gate I A) n→ℕ
  | _,.empty=>0
  | _,.push p g=>cost p+charge g

theorem build_cost {n:ℕ} (p:Program (RationalCircuit.Gate I A) n):(build p).cost=cost p:=by
  induction p with
  | empty=>rfl
  | push p g ih=>cases g <;>simp only [build,Registers.leaf,Registers.binary,cost,charge,Nat.add_zero,ih]

def trace (t:RationalCircuit.Trace I A):Trace I A:=
  let p:=build t.program
  ⟨p.cost,p.body,p.wire t.output⟩

theorem trace_cost (t:RationalCircuit.Trace I A):(trace t).cost=cost t.program:=build_cost t.program

end Paper7.RationalCharged.Normalize
#print axioms Paper7.RationalCharged.Normalize.trace_cost
