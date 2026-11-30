import Paper7.AlgebraPlacementSum
import Paper7.WordSimulationInverse

/-! A complete Boolean circuit for each canonical original entry.
Every conditional unary is selected directly from the supplied bit and
the verified finite-word multiplier is charged at its actual AIG bound. -/

namespace Paper7.Placement.Entry

open WordSimulation
open scoped BigOperators

def select {I : Type} (p : ℕ) (i : I) (d : ℕ) : Block I (Fin p) :=
  Block.vector p (fun k => .binary (fun bit _ => (BitVec.ofNat p (unary d bit)).getLsbD k.val) i i)

theorem select_correct {I : Type} (p : ℕ) (i : I) (d : ℕ) (x : I→Bool) :
    (select p i d).run x=bits (BitVec.ofNat p (unary d (x i))) := by
  funext k
  simp [select,Block.run,bits]

theorem select_gates {I : Type} (p : ℕ) (i : I) (d : ℕ) : (select p i d).gates=p := by
  simp [select,Block.gates]

def circuit {I : Type} (p b : ℕ) (d : I→ℕ) : (n : ℕ)→(Fin n→I)→Block I (Fin p)
  | 0, _ => literal (BitVec.ofNat p (2^b))
  | n+1, ports => RingOp.mul.join (select p (ports 0) (d (ports 0))) (circuit p b d n (fun i => ports i.succ))

theorem circuit_correct {I : Type} (p b : ℕ) (d : I→ℕ) (n : ℕ) (ports : Fin n→I) (x : I→Bool) :
    (circuit p b d n ports).run x=bits (BitVec.ofNat p (2^b*∏i,unary (d (ports i)) (x (ports i)))) := by
  induction n with
  | zero => simp [circuit]
  | succ n ih =>
    rw [circuit,RingOp.join_correct,select_correct,ih,bitWord_bits,bitWord_bits,Fin.prod_univ_succ]
    change bits (BitVec.ofNat p _*BitVec.ofNat p _)=_
    rw [BitVec.ofNat_mul_ofNat]; congr 2; ring

theorem circuit_cost {I : Type} (p b : ℕ) (d : I→ℕ) (n : ℕ) (ports : Fin n→I) :
    (circuit p b d n ports).gates≤2+n*(3*p+1+(p+1)*(15*p)) := by
  induction n with
  | zero => simp [circuit]
  | succ n ih =>
    dsimp only [circuit]
    have hh := RingOp.join_cost RingOp.mul (select p (ports 0) (d (ports 0)))
      (circuit p b d n (fun i => ports i.succ))
    rw [select_gates] at hh
    dsimp only [RingOp.extra] at hh
    have hc := ih (fun i => ports i.succ)
    rw [Nat.succ_mul]
    omega

theorem actual_entry {I : Type} [Fintype I] (h b n : ℕ) (ports : Fin n≃I) (d : I→ℕ) (x : I→Bool) :
    let p := CanonicalLift.creation h b
    (bitWord ((circuit p b d n ports).run x)).toNat=2^b*value h d x ∧
    (circuit p b d n ports).gates≤2+n*(3*p+1+(p+1)*(15*p)) := by
  refine ⟨?_,circuit_cost _ _ _ _ _⟩
  rw [circuit_correct,bitWord_bits,BitVec.toNat_ofNat,Equiv.prod_comp ports (fun i => unary (d i) (x i))]
  have hp : 2^(CanonicalLift.creation h b)=2^b*2^(4*h+1) := by
    rw [←pow_add]; unfold CanonicalLift.creation; congr 1
  rw [hp,Nat.mul_mod_mul_left]; rfl

theorem degree_budget {I : Type} [Fintype I] (h b n : ℕ) (hn : n≤4*h) (ports : Fin n≃I) (d : I→ℕ) :
    let p := CanonicalLift.creation h b
    (circuit p b d n ports).gates≤2+76*h*(p+1)^2 := by
  let p := CanonicalLift.creation h b
  have hq : 3*p+1+(p+1)*(15*p)≤19*(p+1)^2 := by nlinarith
  calc
    _ ≤ 2+n*(3*p+1+(p+1)*(15*p)) := circuit_cost _ _ _ _ _
    _ ≤ 2+(4*h)*(19*(p+1)^2) := Nat.add_le_add_left (Nat.mul_le_mul hn hq) _
    _ = _ := by ring

#print axioms actual_entry
#print axioms degree_budget

end Paper7.Placement.Entry
