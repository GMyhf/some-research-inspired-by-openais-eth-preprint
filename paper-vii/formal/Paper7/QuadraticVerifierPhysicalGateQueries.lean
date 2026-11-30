import Paper7.QuadraticVerifierSelectedSamples
import Paper7.CircuitEncodingFile

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF CircuitEncoding Selected

def operator (g : Gate I n):Op I n:=match g with
  | .input i=>.unary id (.inl i)
  | .constant b=>.constant b
  | .binary f i j=>.binary f (.inr i) (.inr j)
theorem gate_value (g : Gate I n) (x : I→Bool) (v : Fin n→Bool):(operator g).value x v=g.value x v:=by cases g <;>rfl

def override (b : Option Bool) (g : Op I n):Op I n:=match b with | some x=>.constant x | none=>g
def table : {n : ℕ}→Program (Gate I) n→(Fin n→Option Bool)→Program (Op I) n
  | _,.empty,_=>.empty
  | _,.push p g,f=>.push (table p (fun i=>f i.succ)) (override (f 0) (operator g))

def full (c : Fin n→Bool) (z : Sel c→Bool) (i : Fin n):Option Bool:=if h:c i=true then some (z ⟨i,h⟩) else none
def restore (f : Fin n→Option Bool) (j i : Fin n):Option Bool:=if i=j then none else f i

theorem original (p : Program (Gate I) n) (c : Fin n→Bool) (x : I→Bool) (z : Sel c→Bool):
    (table p (full c z)).run (Op.value x)=evaluate p c x z:=by
  induction p with
  | empty=>exact funext (fun i=>i.elim0)
  | @push n p g ih=>
    let cc:=fun i : Fin n=>c i.succ
    have tail_:(fun i=>full c z i.succ)=full cc (tail c z):=by funext i;rfl
    funext i;cases i using Fin.cases with
    | zero=>
      simp only [table,Program.run,Fin.cases_zero,tail_,ih,Selected.evaluate,Fin.cons_zero]
      by_cases chosen:c 0=true
      · simp [full,chosen,override,Op.value,Op.apply]
      · simp [full,chosen,override,gate_value,cc]
    | succ i=>
      simpa only [table,Program.run,Fin.cases_succ,tail_,Selected.evaluate,Fin.cons_succ] using congrFun (ih cc (tail c z)) i

theorem probed (p : Program (Gate I) n) (c : Fin n→Bool) (x : I→Bool) (z : Sel c→Bool) (j : Fin n):
    (table p (restore (full c z) j)).run (Op.value x) j=expected p x (evaluate p c x z) j:=by
  induction p with
  | empty=>exact j.elim0
  | @push n p g ih=>
    let cc:=fun i : Fin n=>c i.succ
    cases j using Fin.cases with
    | zero=>
      have tails:(fun i : Fin n=>restore (full c z) 0 i.succ)=full cc (tail c z):=by
        funext i;rw [restore,if_neg (Fin.succ_ne_zero _)];rfl
      change (override (restore (full c z) 0 0) (operator g)).value x ((table p (fun i=>restore (full c z) 0 i.succ)).run (Op.value x))=g.value x _
      rw [show restore (full c z) 0 0=none from if_pos rfl,tails,original];change (operator g).value x _=g.value x _
      rw [gate_value];rfl
    | succ j=>
      have tails:(fun i : Fin n=>restore (full c z) j.succ i.succ)=restore (full cc (tail c z)) j:=by
        funext i;simp only [restore,Fin.succ_inj];rfl
      simpa only [table,Program.run,Fin.cases_succ,tails,expected,evaluate,Fin.cons_succ] using ih cc (tail c z) j

def probe (p : Program (Gate I) n) (out : Fin n) (c : Fin n→Bool) (x : I→Bool) (z : Sel c→Bool):Sel c⊕Unit→Bool
  | .inl j=>Bool.xor (z j) ((table p (restore (full c z) j.val)).run (Op.value x) j.val)
  | .inr _=>!((table p (full c z)).run (Op.value x) out)

theorem result (p : Program (Gate I) n) (out : Fin n) (c : Fin n→Bool) (x : I→Bool) (z : Sel c→Bool) (j):
    GateRows.bit (probe p out c x z j)=Selected.equation p out c x z j:=by
  rcases j with j|u
  · simp only [probe,probed,Selected.equation];cases z j <;>cases expected p x (evaluate p c x z) j.val <;>decide
  · simp only [probe,original,Selected.equation];cases evaluate p c x z out <;>decide

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.result

