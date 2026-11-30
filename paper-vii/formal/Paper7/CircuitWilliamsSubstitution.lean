import Paper7.CircuitReductionAllSizeSpeed

/-! Actual fan-in-two C1 wire substitution. Each copied gate is
appended once to the caller's chronological table. Primary inputs of
the appended program refer to the designated earlier wires. -/
namespace Paper7.CircuitWilliams
open CircuitEncoding SharedCircuit

def keep (m:ℕ):Wire I n→Wire I (n+m)
  | .inl i=>.inl i
  | .inr i=>.inr ⟨i.val+m,by have:=i.isLt;omega⟩

def plugWire (ρ:J→Wire I n) (m:ℕ):Wire J m→Wire I (n+m)
  | .inl i=>keep m (ρ i)
  | .inr i=>.inr ⟨i.val,by have:=i.isLt;omega⟩

def plug (p:Program (Op I) n) (ρ:J→Wire I n):{m:ℕ}→Program (Op J) m→Program (Op I) (n+m)
  | _,.empty=>p
  | m+1,.push t g=>.push (plug p ρ t) (g.rename (plugWire ρ m))

theorem keep_succ (v:Wire I n) (m:ℕ):keep (m+1) v=lift (keep m v):=by
  cases v with
  | inl v=>rfl
  | inr v=>rfl

theorem plug_eval (p:Program (Op I) n) (ρ:J→Wire I n) (q:Program (Op J) m) (x:I→Bool):
    (∀a:Wire I n,env (plug p ρ q) x (keep m a)=env p x a) ∧
    ∀b:Wire J m,env (plug p ρ q) x (plugWire ρ m b)=env q (fun j=>env p x (ρ j)) b:=by
  induction q with
  | empty=>
    constructor
    · rintro (i|i) <;>rfl
    · rintro (j|j)
      · change env p x (keep 0 (ρ j))=env p x (ρ j)
        generalize ρ j=v;cases v <;>rfl
      · exact Fin.elim0 j
  | @push m q g ih=>
    let body:=plug p ρ q;let new:=g.rename (plugWire ρ m)
    have old (a:Wire I n):env (plug p ρ (.push q g)) x (keep (m+1) a)=env p x a:=by
      rw [keep_succ];exact (env_lift body new x (keep m a)).trans (ih.1 a)
    refine ⟨old,?_⟩;rintro (j|j)
    · exact old (ρ j)
    · refine Fin.cases ?_ (fun j=>?_) j
      · change (g.rename (plugWire ρ m)).apply (env body x)=g.apply (env q (fun j=>env p x (ρ j)))
        rw [Op.renamed];exact congrArg g.apply (funext ih.2)
      · change env (.push body new) x (lift (plugWire ρ m (.inr j)))=_
        exact (env_lift body new x _).trans (ih.2 (.inr j))

structure Board (I J:Type) where
  gates:ℕ
  table:Program (Op I) gates
  outputs:J→Wire I gates

def Board.read (b:Board I J) (x:I→Bool):J→Bool:=fun j=>env b.table x (b.outputs j)
def Board.compose (b:Board I J) (c:Circuit J):Circuit I:=
  ⟨b.gates+c.gates,plug b.table b.outputs c.table,plugWire b.outputs c.gates c.output⟩

theorem Board.composed (b:Board I J) (c:Circuit J) (x:I→Bool):
    (b.compose c).eval x=c.eval (b.read x):=(plug_eval b.table b.outputs c.table x).2 c.output

end Paper7.CircuitWilliams
#print axioms Paper7.CircuitWilliams.plug_eval
#print axioms Paper7.CircuitWilliams.Board.composed
