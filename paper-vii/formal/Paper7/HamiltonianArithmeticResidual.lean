import Paper7.HomogeneousCompilation
import Mathlib.Data.Nat.Choose.Sum

/-! Valence-count expansion for a bounded-degree arithmetic witness. Scaling
all indeterminates by T separates precomputable ground constants. An
arbitrary multiplication introduces the one explicit T precisely on the
branch where both positive-order children are requested. -/
noncomputable section
namespace Paper7.HamiltonianResidual
open TreeDescent SharedCircuit MvPolynomial
open scoped BigOperators
variable {K I:Type} [Field K]
abbrev P (I K:Type) [Field K]:=MvPolynomial I K
abbrev U (I K:Type) [Field K]:=Polynomial (P I K)

structure Value (I K:Type) [Field K] where
  base:K
  tail:U I K

def scalar (k:K):U I K:=Polynomial.C (C k)
def Value.whole (a:Value I K):U I K:=scalar a.base+Polynomial.X*a.tail

def variable_ (i:I):Value I K:=⟨0,Polynomial.C (X i)⟩
def constant_ (k:K):Value I K:=⟨k,0⟩
def add_ (a b:Value I K):Value I K:=⟨a.base+b.base,a.tail+b.tail⟩
def sub_ (a b:Value I K):Value I K:=⟨a.base-b.base,a.tail-b.tail⟩
def mul_ (a b:Value I K):Value I K:=⟨a.base*b.base,
  scalar b.base*a.tail+scalar a.base*b.tail+Polynomial.X*(a.tail*b.tail)⟩

theorem add_whole (a b:Value I K):(add_ a b).whole=a.whole+b.whole:=by simp [add_,Value.whole,scalar];ring
theorem sub_whole (a b:Value I K):(sub_ a b).whole=a.whole-b.whole:=by simp [sub_,Value.whole,scalar];ring
theorem mul_whole (a b:Value I K):(mul_ a b).whole=a.whole*b.whole:=by simp [mul_,Value.whole,scalar];ring

def gate {n:ℕ} (g:ArithGate I K n) (a:Fin n→Value I K):Value I K:=match g with
  | .input i=>variable_ i
  | .constant k=>constant_ k
  | .add x y=>add_ (a x) (a y)
  | .sub x y=>sub_ (a x) (a y)
  | .mul x y=>mul_ (a x) (a y)
  | .oneMinus x=>sub_ (constant_ 1) (a x)

theorem gate_correct {n:ℕ} (g:ArithGate I K n) (a:Fin n→Value I K) (x:Fin n→P I K)
    (agree:∀j,(a j).whole=DegreeComponent.scale (x j)):
    (gate g a).whole=DegreeComponent.scale (ArithGate.interpret X (g.mapConstants C) x):=by
  cases g with
  | input i=>simp [gate,variable_,Value.whole,scalar,ArithGate.mapConstants,ArithGate.interpret,DegreeComponent.scale]
  | constant k=>simp [gate,constant_,Value.whole,scalar,ArithGate.mapConstants,ArithGate.interpret,DegreeComponent.scale]
  | add i j=>simp [gate,add_whole,ArithGate.mapConstants,ArithGate.interpret,agree]
  | sub i j=>simp [gate,sub_whole,ArithGate.mapConstants,ArithGate.interpret,agree]
  | mul i j=>simp [gate,mul_whole,ArithGate.mapConstants,ArithGate.interpret,agree]
  | oneMinus i=>
    change (sub_ (constant_ 1) (a i)).whole=DegreeComponent.scale (1-x i)
    rw [sub_whole,agree,map_sub,map_one];simp [constant_,Value.whole,scalar]

theorem program {n:ℕ} (p:Program (ArithGate I K) n):
    ∀j,(p.run gate j).whole=DegreeComponent.scale (p.formal.values X j):=by
  induction p with
  | empty=>intro j;exact Fin.elim0 j
  | push p g ih=>intro j;refine Fin.cases (gate_correct g _ _ ih) ih j

theorem constant_term {n:ℕ} (p:Program (ArithGate I K) n) (j:Fin n):
    C (p.run gate j).base=homogeneousComponent 0 (p.formal.values X j):=by
  rw [←DegreeComponent.scale_coefficient,←program];simp [Value.whole,scalar]

theorem residual_degree {n:ℕ} (p:Program (ArithGate I K) n) (j:Fin n) (d:ℕ):
    (p.run gate j).tail.coeff d=homogeneousComponent (d+1) (p.formal.values X j):=by
  rw [←DegreeComponent.scale_coefficient,←program];simp [Value.whole,scalar]

section Expand
variable {R:Type*} [CommSemiring R]
/-- Choose the r nonbranching requests, then the l of these sent to
 the left. The remaining e-r requests use both predecessors. -/
theorem mixed (A B l r t:R) (e:ℕ):
    (l*A+r*B+t*(A*B))^e=∑s∈Finset.range (e+1),∑u∈Finset.range (s+1),
      ((e.choose s:R)*(s.choose u:R)*l^u*r^(s-u))*t^(e-s)*A^(u+(e-s))*B^((s-u)+(e-s)):=by
  rw [add_pow];apply Finset.sum_congr rfl;intro s _
  rw [add_pow,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro u _
  simp only [mul_pow,pow_add];ring
end Expand
end Paper7.HamiltonianResidual
#print axioms Paper7.HamiltonianResidual.program
#print axioms Paper7.HamiltonianResidual.residual_degree
#print axioms Paper7.HamiltonianResidual.mixed
