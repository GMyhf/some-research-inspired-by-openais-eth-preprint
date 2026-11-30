import Paper7.HamiltonianCircuitRegisters

/-! Polynomial cost register source for every actual VP/VNP witness;
constants never pass through an encoding as Boolean data. -/
noncomputable section
namespace Paper7.HamiltonianRegisters
open TreeDescent SharedCircuit BalancedFactors MvPolynomial
variable {K G:Type} [Field K]

def atom {n:ℕ}:Wire K G→ArithGate G K n
  | .inl i=>.input i
  | .inr k=>.constant k

def convertGate {n:ℕ}:ArithGate (Leaf K G) K n→ArithGate G K n
  | .input i=>atom i
  | .constant k=>.constant k
  | .add i j=>.add i j
  | .sub i j=>.sub i j
  | .mul i j=>.mul i j
  | .oneMinus i=>.oneMinus i

def native : {n:ℕ}→Program (ArithGate (Leaf K G) K) n→Program (ArithGate G K) n
  | _,.empty=>.empty
  | _,.push p g=>(native p).push (convertGate g)

theorem convert_correct {n:ℕ} (g:ArithGate (Leaf K G) K n) (z:Fin n→MvPolynomial G K):
    ArithGate.interpret X ((convertGate g).mapConstants C) z=
    ArithGate.interpret (Wire.evalMap C X) (g.mapConstants C) z:=by
  cases g <;>first |rfl|rename_i w;cases w <;>rfl

theorem native_correct {n:ℕ} (p:Program (ArithGate (Leaf K G) K) n):
    (native p).formal.values X=BalancedFactors.values p (Wire.evalMap C X):=by
  induction p with
  | empty=>funext i;exact i.elim0
  | push p g ih=>
    funext i;refine Fin.cases ?_ (fun i=>congrFun ih i) i
    change ArithGate.interpret X _ ((native p).formal.values X)=_
    rw [ih];exact convert_correct ..

theorem original (c:Circuit K G Unit):∃n:ℕ,n≤3*c.gates+1 ∧ ∃p:Program (ArithGate G K) n,∃i:Fin n,
    p.formal.values X i=c.evalMap C X ():=by
  obtain ⟨m,small,p,r,sound⟩:=registers c
  cases r with
  | leaf w=>
    refine ⟨1,by omega,Program.empty.push (atom w),0,?_⟩
    cases w <;>exact sound
  | gate j=>
    let q:=BalancedFactors.compile (K:=K) p
    refine ⟨q.size,?_,native q.slp,q.keep j,?_⟩
    · change (BalancedFactors.compile (K:=K) p).size≤_
      rw [BalancedFactors.compile_size];omega
    · rw [native_correct];exact (BalancedFactors.compile_value p (Wire.evalMap C X) j).trans sound

end Paper7.HamiltonianRegisters
#print axioms Paper7.HamiltonianRegisters.original
