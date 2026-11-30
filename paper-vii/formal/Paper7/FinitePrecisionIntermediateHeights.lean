import Paper7.FinitePrecisionGridEvaluation

/-! The height bounds also hold at intermediate powers and at every node
of one completed local port expression. -/

namespace Paper7.IntermediateHeights

open TreeDescent IntegerTerms IntegerPorts IntegerGrid PortPolynomial PortTableCircuit
  DefinitionalCNF CNFCloning
open scoped BigOperators Classical

def Within {I O:Type} : (p:Circuit ℤ I O)→(I→ℤ)→ℤ→Prop
  | .wiring f,x,H=>∀o,|Wire.eval x (f o)|≤H
  | .gate o a b,x,H=>|o.eval (Wire.eval x a) (Wire.eval x b)|≤H
  | .seq p q,x,H=>Within p x H ∧ Within q (p.run x) H
  | .par p q,x,H=>Within p x H ∧ Within q x H
  | .bundle f,x,H=>∀j,Within (f j) x H

theorem weaken {I O:Type} (p:Circuit ℤ I O) (x:I→ℤ) {H K:ℤ} (h:H≤K) (ok:Within p x H) : Within p x K := by
  induction p with
  | wiring f=>exact fun o=>(ok o).trans h
  | gate o a b=>exact ok.trans h
  | seq p q hp hq=>exact ⟨hp x ok.1,hq _ ok.2⟩
  | par p q hp hq=>exact ⟨hp x ok.1,hq x ok.2⟩
  | bundle f ih=>exact fun j=>ih j x (ok j)

theorem run_power (j:ℕ) (x:ℤ) : (PowerCircuit.power (R:=ℤ) j).run (fun _=>x) ()=x^j := by
  rw [←run_id];exact PowerCircuit.value (RingHom.id ℤ) _ _

theorem powers (t:ℕ) (x M:ℤ) (one:1≤M) (hx:|x|≤M) :
    Within (PowerCircuit.power t) (fun _=>x) (M^(max t 1)) := by
  have powFit (j k:ℕ) (hj:j≤k) : |x^j|≤M^k := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ one hj)
  induction t using Nat.binaryRec' with
  | zero=>
    simpa [PowerCircuit.power,Within,Wire.eval] using one
  | bit b t positive ih=>
    rw [PowerCircuit.power,Nat.binaryRec'_eq b t positive]
    have ht:t≤Nat.bit b t:=by cases b <;> simp [Nat.bit] <;> omega
    have mx:max t 1≤max (Nat.bit b t) 1:=max_le_max_right 1 ht
    have top:=weaken _ _ (pow_le_pow_right₀ one mx) ih
    have inp:|x|≤M^(max (Nat.bit b t) 1):=hx.trans ((show M=M^1 by simp).le.trans
      (pow_le_pow_right₀ one (le_max_right ..)))
    refine ⟨⟨fun _=>inp,top⟩,?_⟩
    cases b with
    | false=>
      change |(PowerCircuit.power t).run (fun _=>x) ()*(PowerCircuit.power t).run (fun _=>x) ()|≤_
      rw [run_power,←pow_add]
      exact powFit _ _ (by simp [Nat.bit];omega)
    | true=>
      change ( (∀_:Unit,|x|≤_) ∧ |(PowerCircuit.power t).run (fun _=>x) ()*(PowerCircuit.power t).run (fun _=>x) ()|≤_) ∧
        |((PowerCircuit.power t).run (fun _=>x) ()*(PowerCircuit.power t).run (fun _=>x) ())*x|≤_
      rw [run_power,←pow_add,←pow_succ]
      exact ⟨⟨fun _=>inp,powFit _ _ (by simp [Nat.bit];omega)⟩,powFit _ _ (by simp [Nat.bit];omega)⟩

variable {E V I:Type} [Fintype E] (owner:E→V) (v:V)
  (entry:(Port owner v→Bool)→Expr ℤ I) (basis:E→Bool→Expr ℤ I)

theorem local_values (x:I→ℤ) (A:ℤ) (hA:2≤A) (d u w:ℕ) (hd:Fintype.card (Port owner v)≤d)
    (ec:∀t,(entry t).ops≤u) (bc:∀e b,(basis e b).ops≤w)
    (ev:∀t,Leaves x A (entry t)) (bv:∀e b,Leaves x A (basis e b)) :
    Values x (A^(2^d*(d*(w+1)+u+2)+1)) (localExpr owner v entry basis) := by
  let L:=localExpr owner v entry basis
  have ok:Leaves x A L:=sum_list x A (by omega) _ (fun t=>⟨ev t,product x A (by omega) _ (fun _=>bv _ _)⟩)
  have hc: L.ops≤2^d*(d*(w+1)+u+2) :=
    (local_cost owner v entry basis u w ec bc).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _) _))
  exact IntegerTerms.weaken _ (pow_le_pow_right₀ (by omega : 1≤A) (Nat.add_le_add_right hc 1)) _ (all_values x A hA L ok)

#print axioms powers
#print axioms local_values

end Paper7.IntermediateHeights
