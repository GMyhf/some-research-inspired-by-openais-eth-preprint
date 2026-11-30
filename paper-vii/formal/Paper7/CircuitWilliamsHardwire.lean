import Paper7.CircuitWilliamsSubstitution

/-! Fix the instance portion of a guessed decision circuit. The new
chronological DAG has the advertised free address inputs and adds just
one actual constant gate per hardwired input, including the empty case. -/
namespace Paper7.CircuitWilliams
open CircuitEncoding SharedCircuit

def literals (I:Type):(n:ℕ)→(Fin n→Bool)→Program (Op I) n
  | 0,_=>.empty
  | n+1,x=>.push (literals I n (fun i=>x i.succ)) (.constant (x 0))

theorem literals_read (I:Type) (n:ℕ) (x:Fin n→Bool) (y:I→Bool) (i:Fin n):
    env (literals I n x) y (.inr i)=x i:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact (env_lift (literals I n (fun t=>x t.succ)) (.constant (x 0)) y (.inr j)).trans
        (ih (fun t=>x t.succ) j)

def hardwired (m:ℕ) (x:Fin n→Bool):Board (Fin m) (Fin (n+m)):=
  ⟨n,literals (Fin m) n x,Fin.addCases (fun i=>.inr i) (fun j=>.inl j)⟩

theorem hardwired_read (m:ℕ) (x:Fin n→Bool) (y:Fin m→Bool):
    (hardwired m x).read y=Fin.append x y:=by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [hardwired,Board.read,Fin.addCases_left,Fin.append_left]
    exact literals_read _ n x y j
  · simp only [hardwired,Board.read,Fin.addCases_right,Fin.append_right]
    rfl

def restrictInstance (x:Fin n→Bool) (c:Circuit (Fin (n+m))):Circuit (Fin m):=(hardwired m x).compose c

theorem restricted (x:Fin n→Bool) (c:Circuit (Fin (n+m))):
    (restrictInstance x c).gates=n+c.gates ∧
    ∀y:Fin m→Bool,(restrictInstance x c).eval y=c.eval (Fin.append x y):=by
  refine ⟨rfl,?_⟩
  intro y
  rw [restrictInstance,Board.composed,hardwired_read]

end Paper7.CircuitWilliams
#print axioms Paper7.CircuitWilliams.restricted
