import Paper7.CircuitBlocksSparseGate
import Paper7.QuadraticVerifierSelected

/-! An executable gate-by-gate low-degree certificate. Both the true
pre-override output and the wire used by its descendants are stored.
An explicitly selected gate receives its supplied coordinate only
after its original residual has been checked. -/

namespace Paper7.CircuitBlocks.Certificate
open SharedCircuit TruthCNF QuadraticVerifier BackdoorCount Selected

def constantBit (b : Bool) : Terms d := if b then [∅] else []

def evaluateGate (ins : I→Terms d) (old : Fin k→Terms d) : Gate I k→Terms d
  | .input i => collect (ins i)
  | .constant b => constantBit b
  | .binary op i j => gate op (old i) (old j)

theorem evaluateGate_value (ins : I→Terms d) (old : Fin k→Terms d) (g : Gate I k)
    (x : I→Bool) (v : Fin k→Bool) (y : X d)
    (hi : ∀i,sparseEval (ins i) y=GateRows.bit (x i)) (ho : ∀j,sparseEval (old j) y=GateRows.bit (v j)) :
    sparseEval (evaluateGate ins old g) y=GateRows.bit (g.value x v) := by
  cases g with
  | input i => exact (collect_eval _ _).trans (hi i)
  | constant b => cases b <;> simp [evaluateGate,constantBit,sparseEval,GateRows.bit,Gate.value]
  | binary op i j => exact gate_eval op _ _ _ _ _ (ho i) (ho j)

structure Tables (d n : ℕ) where
  predicted : Fin n→Terms d
  output : Fin n→Terms d

def scan (ins : I→Terms d) : {n : ℕ}→Program (Gate I) n→(Fin n→Option (Terms d))→Option (Tables d n)
  | _,.empty,_ => some ⟨Fin.elim0,Fin.elim0⟩
  | _,.push p g,over => do
    let prev ← scan ins p (over ∘ Fin.succ)
    let q := evaluateGate ins prev.output g
    if check q then
      let w := (over 0).getD q
      if check w then return ⟨Fin.cons q prev.predicted,Fin.cons w prev.output⟩ else none
    else none

def overrides (c : Fin n→Bool) (z : Sel c→Terms d) (i : Fin n) :=
  if h : c i=true then some (z ⟨i,h⟩) else none

def ScanOk (r : Tables d n) (p : Program (Gate I) n) (y : X d)
    (x : I→Bool) (v : Fin n→Bool) := ∀j,
  sparseEval (r.predicted j) y=GateRows.bit (expected p x v j) ∧
  sparseEval (r.output j) y=GateRows.bit (v j) ∧ check (r.predicted j)=true ∧ check (r.output j)=true

theorem scan_exact (ins : I→Terms d) (p : Program (Gate I) n) (c : Fin n→Bool) (z : Sel c→Terms d)
    (r : Tables d n) (pass : scan ins p (overrides c z)=some r) (y : X d)
    (x : I→Bool) (v : Sel c→Bool) (hi : ∀i,sparseEval (ins i) y=GateRows.bit (x i))
    (hz : ∀j,sparseEval (z j) y=GateRows.bit (v j)) :
    ScanOk r p y x (evaluate p c x v) := by
  induction p with
  | empty => exact fun j => Fin.elim0 j
  | @push n p g ih =>
    let c' (i : Fin n) := c i.succ
    let z' (j : Sel c') := z ⟨j.val.succ,j.property⟩
    let v' (j : Sel c') := v ⟨j.val.succ,j.property⟩
    have ho : overrides c z ∘ Fin.succ=overrides c' z' := rfl
    simp only [scan,ho] at pass
    cases hp : scan ins p (overrides c' z') with
    | none => simp [hp] at pass
    | some rec =>
      have old := ih c' z' rec hp v' (fun j => hz ⟨j.val.succ,j.property⟩)
      let q := evaluateGate ins rec.output g
      let w := (overrides c z 0).getD q
      by_cases cq : check q=true
      · by_cases cw : check w=true
        · have eq : (⟨Fin.cons q rec.predicted,Fin.cons w rec.output⟩ : Tables d (n+1))=r := by
            simpa [hp,q,w,cq,cw] using pass
          subst r
          intro j
          refine Fin.cases ?_ (fun t => old t) j
          have val := evaluateGate_value ins rec.output g x (evaluate p c' x v') y hi (fun t => (old t).2.1)
          refine ⟨val,?_,cq,cw⟩
          by_cases sel : c 0=true
          · simpa [w,overrides,sel,evaluate] using hz ⟨0,sel⟩
          · simpa [w,overrides,sel,evaluate,q] using val
        · simp [hp,q,w,cq,cw] at pass
      · simp [hp,q,cq] at pass

end Paper7.CircuitBlocks.Certificate
#print axioms Paper7.CircuitBlocks.Certificate.scan_exact
