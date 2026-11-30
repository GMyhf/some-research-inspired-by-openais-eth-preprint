import Paper7.FinitePrecisionPortHeights
import Paper7.RegularPortCertificate

/-! Numerical specializations of the actual bounded-arity Boolean and
K-grid circuits. Their original independent weights are input words. -/

namespace Paper7.IntegerPorts

open TreeDescent IntegerTerms IntegerGrid IntegerCircuit BinaryPanel WordSimulation
  DefinitionalCNF CNFCloning
open scoped BigOperators Classical

variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V) (U:V→Bool→ℤ)
 (small:∀c∈F,c.length≤3) (rare:∀v,occurrences F v≤3)

def boolPrice :=113*Fintype.card V+89*F.length+1
def gridPrice :=57*Fintype.card V+89*F.length+1

def bpoint (y:Position F→Bool) (e:Position F) : ℤ :=if y e then 1 else 0

def boolBits (h:ℕ) := (h+1)*(boolPrice F+1)
def gridBits (k h:ℕ) := leafBits k h*(gridPrice F+1)

theorem run_id {I O:Type} (p:Circuit ℤ I O) (x:I→ℤ) :
    p.evalMap (RingHom.id ℤ) x=p.run x := by
  induction p with
  | wiring f=>rfl
  | gate o l r=>rfl
  | seq p q hp hq=>change q.evalMap _ (p.evalMap _ x)=_;rw [hp,hq];rfl
  | par p q hp hq=>change Sum.elim (p.evalMap _ x) (q.evalMap _ x)=_;rw [hp,hq];rfl
  | bundle f ih=>funext i;exact congrFun (ih i x) ()

omit [Fintype V] [DecidableEq V] in
theorem evaluates (p:Circuit ℤ (BooleanPortCircuit.Input F) Unit) (y:Position F→ℤ) :
    p.run (inputs F U y) ()=MvPolynomial.eval y (p.evalMap MvPolynomial.C
      (Sum.elim (fun q:V×Bool=>MvPolynomial.C (U q.1 q.2)) MvPolynomial.X) ()) := by
  let xx: BooleanPortCircuit.Input F→MvPolynomial (Position F) ℤ :=
    Sum.elim (fun q:V×Bool=>MvPolynomial.C (U q.1 q.2)) MvPolynomial.X
  have ho:=RegularPortCertificate.map_evaluation (MvPolynomial.C:ℤ→+*_) (MvPolynomial.eval y) p xx ()
  have hc:(MvPolynomial.eval y).comp MvPolynomial.C=RingHom.id ℤ:=by ext; simp
  have hx:MvPolynomial.eval y ∘ xx=inputs F U y:=by
    funext i;cases i <;> simp [xx,inputs]
  rw [hc,hx,run_id] at ho
  exact ho

include small rare in
theorem boolean_height (h:ℕ) (fit:∀v b,|U v b|≤(2:ℤ)^h) (y:Position F→Bool) :
    let x:=inputs F U (bpoint F y)
    Values x ((2:ℤ)^boolBits F h) (BooleanPortCircuit.expr F) := by
  let A:ℤ:=2^(h+1)
  have a:(2:ℤ)≤A:=by
    change (2:ℤ)≤2^(h+1)
    exact (show (2:ℤ)=2^1 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hu v b:|U v b|≤A:=(fit v b).trans (pow_le_pow_right₀ (by norm_num) (by omega : h≤h+1))
  have hy (e:Position F):|bpoint F y e|≤A:=by unfold bpoint; split <;> simp <;> omega
  have ok:=boolean F U (bpoint F y) A (by omega) hu hy
  have op : (BooleanPortCircuit.expr (R:=ℤ) F).ops≤boolPrice F:=by
    simpa only [Expr.compile_ops] using BooleanPortCircuit.cost (R:=ℤ) F small rare
  apply weaken _ _ _ (all_values _ _ a _ ok)
  change ((2:ℤ)^(h+1))^_≤2^_
  rw [←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right op 1)

theorem at_output {I:Type} {x:I→ℤ} {A:ℤ} (p:Expr ℤ I) (h:Values x A p) : |p.value x|≤A := by
  cases p with
  | atom _=>exact h
  | binary _ _ _=>exact h.1

include small rare in
theorem boolean_bits (h:ℕ) (fit:∀v b,|U v b|≤(2:ℤ)^h) (y:Position F→Bool) :
    let p:= (BooleanPortCircuit.expr (R:=ℤ) F).compile
    let W:=boolBits F h+2
    let x:=inputs F U (bpoint F y)
    let code:=IntegerCircuit.compile W p
    code.gates≤2+boolPrice F*gateBudget W ∧
    (bitWord (fun j=>code.run (words W x) ((),j))).toInt=
      MvPolynomial.eval (bpoint F y) (CNFPortNetwork.polynomial F U) := by
  let p:=(BooleanPortCircuit.expr (R:=ℤ) F).compile
  let x:=inputs F U (bpoint F y)
  have bound:=at_output _ (boolean_height F U small rare h fit y)
  have hb:|p.run x ()|≤(2:ℤ)^boolBits F h:=by simpa only [p,x,Expr.compile_value] using bound
  refine ⟨(IntegerCircuit.cost p).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (BooleanPortCircuit.cost F small rare)) 2),?_⟩
  rw [signed _ _ _ _ hb,evaluates,BooleanPortCircuit.correct]

omit [DecidableEq V] in
theorem grid_run (k:ℕ) (c:ℤ) (z:Position F→ℤ) :
    (GridCNFCircuit.circuit F k c).run (inputs F U z) ()=(GridCNFCircuit.expr F c).value (augmented F U z k) := by
  have pre:(PowerCircuit.all (R:=ℤ) (k-2) (fun e:Position F=>Sum.inr e)).run (inputs F U z)=fun e=>(z e)^(k-2):=by
    funext e
    rw [←run_id]
    exact PowerCircuit.all_value (RingHom.id ℤ) (k-2) _ _ e
  change (GridCNFCircuit.expr F c).compile.run (Sum.elim _ ((PowerCircuit.all ..).run _)) ()=_
  rw [pre,Expr.compile_value];rfl

include small rare in
theorem grid_height (k h:ℕ) (fit:∀v b,|U v b|≤(2:ℤ)^h) (y:Position F→Fin k) :
    let z:=fun e=>node k (y e)
    Values (augmented F U z k) ((2:ℤ)^gridBits F k h) (GridCNFCircuit.expr F (coefficient k)) := by
  let A:ℤ:=2^leafBits k h
  let z:=fun e=>node k (y e)
  have two:=size_lower k h
  have ok:=grid F U z A (by exact (by norm_num : (1:ℤ)≤2).trans two) (fun v b=>fits_data k h _ (fit v b))
    (fun e=>fits_point k h (y e)) k _ (fits_coefficient k h) (fun e=>fits_power k h _ (y e) (by omega))
  have op: (GridCNFCircuit.expr F (coefficient k)).ops≤gridPrice F:=GridCNFCircuit.expr_cost F small rare _
  apply weaken _ _ _ (all_values _ _ two _ ok)
  change ((2:ℤ)^(leafBits k h))^_≤2^_
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.add_le_add_right op 1))

#print axioms boolean_bits
#print axioms grid_height

end Paper7.IntegerPorts
