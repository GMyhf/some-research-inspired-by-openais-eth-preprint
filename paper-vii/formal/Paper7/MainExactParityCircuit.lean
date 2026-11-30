import Paper7.MainParityExact
import Paper7.HomogeneousCompilation

/-! A single shared falling-factorial register suffices to evaluate the
original rational Newton parity indicator with four scalar gates per step. -/
namespace Paper7.MainExactParity
open TreeDescent HomogeneousCompilation Polynomial
variable {S:Type} [CommRing S]
inductive Reg where | input | fall | sum
deriving DecidableEq

def initial: Circuit ℚ Unit Reg:=.wiring (fun r=>match r with
  | .input=>.inl () | .fall | .sum=>.inr 1)

def step (j:ℕ):Circuit ℚ Reg Reg:=
  let diff:=Expr.binary .add (.atom (.inl Reg.input)) (.atom (.inr (-(j:ℚ))))
  let fall:=Expr.binary .mul (.atom (.inl Reg.fall)) diff
  let tmp:=Circuit.par (.wiring (fun r:Reg=>.inl r)) fall.compile
  let term:=Expr.binary .mul (.atom (.inr (scalar (j+1)))) (.atom (.inl (Sum.inr ())))
  let sum:=Expr.binary .add (.atom (.inl (Sum.inl Reg.sum))) term
  .seq tmp (.seq (.par (.wiring (fun i:Reg⊕Unit=>.inl i)) sum.compile)
    (.wiring (fun r=>match r with
      | .input=>.inl (.inl (.inl Reg.input)) | .fall=>.inl (.inl (.inr ())) | .sum=>.inl (.inr ()))))

def build:ℕ→Circuit ℚ Unit Reg
  | 0=>initial
  | j+1=>.seq (build j) (step j)
def evaluator (s:ℕ):Circuit ℚ Unit Unit:=.seq (build s) (.wiring fun _=>.inl Reg.sum)

theorem steps (j:ℕ):(step j).gates=4:=rfl
theorem gates (s:ℕ):(build s).gates=4*s:=by
  induction s with
  | zero=>rfl
  | succ j ih=>change (build j).gates+(step j).gates=_;rw [ih,steps,Nat.mul_succ]

theorem evaluator_cost (s:ℕ):(evaluator s).gates=4*s:=by change (build s).gates+0=_;rw [gates,Nat.add_zero]

noncomputable def meaning (φ:ℚ→+*S) (y:S) (s:ℕ):Reg→S
  | .input=>y
  | .fall=>(descPochhammer ℚ s).eval₂ φ y
  | .sum=>(indicator s).eval₂ φ y

theorem step_value (φ:ℚ→+*S) (y:S) (s:ℕ):
    (step s).evalMap φ (meaning φ y s)=meaning φ y (s+1):=by
  have fall_: (descPochhammer ℚ (s+1)).eval₂ φ y=(descPochhammer ℚ s).eval₂ φ y*(y+φ (-(s:ℚ))):=by
    rw [descPochhammer_succ_right,eval₂_mul,eval₂_sub,eval₂_X]
    simp [sub_eq_add_neg]
  funext r;cases r
  · rfl
  · change _=(descPochhammer ℚ (s+1)).eval₂ φ y
    exact fall_.symm
  · change (indicator s).eval₂ φ y+φ (scalar (s+1))*((descPochhammer ℚ s).eval₂ φ y*(y+φ (-(s:ℚ))))=_
    rw [←fall_];simp [meaning,indicator,eval₂_mul]

theorem build_value (φ:ℚ→+*S) (y:S) (s:ℕ):
    (build s).evalMap φ (fun _=>y)=meaning φ y s:=by
  induction s with
  | zero=>
    funext r;cases r <;> simp [build,initial,Circuit.evalMap,Wire.evalMap,meaning,indicator]
  | succ j ih=>change (step j).evalMap φ ((build j).evalMap φ _) =_;rw [ih,step_value]

theorem evaluator_value (φ:ℚ→+*S) (y:S) (s:ℕ):
    (evaluator s).evalMap φ (fun _=>y) ()=(indicator s).eval₂ φ y:=by
  change (build s).evalMap φ (fun _=>y) Reg.sum=_
  rw [build_value];rfl

end Paper7.MainExactParity
#print axioms Paper7.MainExactParity.evaluator_cost
#print axioms Paper7.MainExactParity.evaluator_value
