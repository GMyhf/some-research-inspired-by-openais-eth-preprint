import Paper7.UniversalPhysicalDescriptor
import Paper7.FinitePrecisionStreamLists

/-! Transparent encodings of arithmetic constants. Rewriting copies every
old constant bit string; only the two fixed strings for zero and one are
inserted. It never evaluates, normalizes or decodes an arbitrary constant. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream MvPolynomial

structure Constants (K : Type) [Zero K] [One K] where
  value : Tape → K
  zero : Tape
  one : Tape
  zero_value : value zero=0
  one_value : value one=1

namespace Constants
variable {K : Type} [Zero K] [One K]
def bit (e:Constants K) (b:Bool) : Tape := if b then e.one else e.zero
theorem bit_value (e:Constants K) (b:Bool) : e.value (e.bit b)=if b then 1 else 0 := by
  cases b <;> simp [bit,e.zero_value,e.one_value]
def budget (e:Constants K) : ℕ := e.zero.length+e.one.length+1
theorem bit_length (e:Constants K) (b:Bool) : (e.bit b).length<e.budget := by
  cases b <;> simp only [bit,Bool.false_eq_true,if_false,if_true,budget] <;> omega
end Constants

abbrev RawGate (I:Type) := ArithGate I Tape

def replaceGate {I J K : Type} [Zero K] [One K] (e:Constants K) (w:J→I⊕Bool)
    {n:ℕ} : RawGate J n → RawGate I n
  | .input j=>match w j with | .inl i=>.input i | .inr b=>.constant (e.bit b)
  | .constant c=>.constant c
  | .add i j=>.add i j
  | .sub i j=>.sub i j
  | .mul i j=>.mul i j
  | .oneMinus i=>.oneMinus i

def replace {I J K : Type} [Zero K] [One K] (e:Constants K) (w:J→I⊕Bool) :
    {n:ℕ} → Program (RawGate J) n → Program (RawGate I) n
  | _,.empty=>.empty
  | _,.push p g=>.push (replace e w p) (replaceGate e w g)

def assigned {I J R:Type} [Zero R] [One R] (w:J→I⊕Bool) (x:I→R) (j:J) : R :=
  (w j).elim x (fun b=>if b then 1 else 0)

theorem replace_gate_value {I J K R:Type} [CommRing K] [CommRing R]
    (e:Constants K) (φ:K→+*R) (w:J→I⊕Bool) (x:I→R) {n:ℕ}
    (g:RawGate J n) (old:Fin n→R) :
    (replaceGate e w g |>.mapConstants (φ∘e.value)).interpret x old=
      (g.mapConstants (φ∘e.value)).interpret (assigned w x) old := by
  cases g with
  | input j=>cases h:w j <;> simp [replaceGate,h,assigned,ArithGate.mapConstants,
      ArithGate.interpret,Constants.bit_value]
  | constant c=>rfl
  | add i j=>rfl
  | sub i j=>rfl
  | mul i j=>rfl
  | oneMinus i=>rfl

theorem replace_value {I J K R:Type} [CommRing K] [CommRing R]
    (e:Constants K) (φ:K→+*R) (w:J→I⊕Bool) (x:I→R) {n:ℕ}
    (p:Program (RawGate J) n) :
    ((replace e w p).mapConstants (φ∘e.value)).values x=
      (p.mapConstants (φ∘e.value)).values (assigned w x) := by
  induction p with
  | empty=>rfl
  | push p g ih=>
    funext i
    refine Fin.cases ?_ (fun j=>congrFun ih j) i
    change ArithGate.interpret x ((replaceGate e w g).mapConstants (φ∘e.value))
      (((replace e w p).mapConstants (φ∘e.value)).values x)=_
    rw [ih,replace_gate_value]
    rfl

noncomputable def polynomial {I K:Type} [CommRing K] (e:Constants K)
    {n:ℕ} (p:Program (RawGate I) n) (o:Fin n) : MvPolynomial I K :=
  (p.mapConstants (C∘e.value)).values X o

theorem projection_value {I J K:Type} [CommRing K] (e:Constants K) (w:J→I⊕Bool)
    {n:ℕ} (p:Program (RawGate J) n) (o:Fin n) :
    polynomial e (replace e w p) o=
      eval₂ C (assigned w (X (R:=K))) (polynomial e p o) := by
  let f:MvPolynomial J K→+*MvPolynomial I K:=eval₂Hom C (assigned w X)
  have nat:=program_naturality f (p.mapConstants (C∘e.value)) X o
  have codes:(p.mapConstants (C∘e.value)).mapConstants f=p.mapConstants (C∘e.value):=by
    clear nat o
    induction p with
    | empty=>rfl
    | push p g ih=>
      change Program.push _ _=Program.push _ _
      rw [ih]
      congr 1
      cases g <;> simp [ArithGate.mapConstants,f]
  rw [codes] at nat
  have inputs:f∘X=assigned w (X (R:=K)):=by funext j;simp [f]
  rw [inputs] at nat
  exact (congrFun (replace_value e C w X p) o).trans nat

theorem original {K:Type} [Field K] (e:Constants K) (p:Source)
    {n:ℕ} (q:Program (RawGate (UniversalExecution.Input p.size×Bool)) n) (o:Fin n)
    (correct:polynomial e q o=(VerifierFamilies.E K).polynomial p.size) :
    polynomial e (replace e p.actualPin q) o=VerifierSoft.polynomial (R:=K) p.value := by
  rw [projection_value,correct]
  have vars:assigned p.actualPin (X (R:=K))=
      (fun z=>TreeDescent.Wire.evalMap C X (p.wire (K:=K) z)):=by
    funext z
    unfold assigned
    rw [p.actual_pin]
    unfold Source.wire
    cases p.pin z <;> simp [TreeDescent.Wire.evalMap]
  rw [vars]
  exact p.projection
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.original
