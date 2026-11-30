import Paper7.CircuitBundles

namespace Paper7.PowerCircuit

open TreeDescent HomogeneousCompilation
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

def square : Circuit R (Unit⊕Unit) Unit := .gate .mul (.inl (.inr ())) (.inl (.inr ()))

def step (b : Bool) : Circuit R (Unit⊕Unit) Unit :=
  if b then .seq (.par (.wiring (fun _ : Unit => .inl (.inl ()))) square)
    (.gate .mul (.inl (.inr ())) (.inl (.inl ()))) else square

def power (k : ℕ) : Circuit R Unit Unit :=
  Nat.binaryRec' (.wiring (fun _ => .inr 1))
    (fun b _ _ q => .seq (.par (.wiring (fun i => .inl i)) q) (step b)) k

omit [CommRing R] in
theorem step_cost (b : Bool) : (step (R:=R) b).gates≤2 := by
  cases b <;> simp [step,square,Circuit.gates]

theorem cost (k : ℕ) : (power (R:=R) k).gates≤2*k.size := by
  induction k using Nat.binaryRec' with
  | zero => simp [power,Circuit.gates]
  | bit b k h ih =>
    have hz : Nat.bit b k≠0 := by simpa [Nat.bit_eq_zero_iff] using h
    rw [power,Nat.binaryRec'_eq b k h,Nat.size_bit hz]
    simp only [Circuit.gates,zero_add]
    change (power (R:=R) k).gates+(step b).gates≤2*(k.size+1)
    have hh := step_cost (R:=R) b
    omega

theorem value (f : R →+* S) (k : ℕ) (x : Unit → S) :
    (power k).evalMap f x ()=(x ())^k := by
  induction k using Nat.binaryRec' with
  | zero => simp [power,Circuit.evalMap,Wire.evalMap]
  | bit b k h ih =>
    rw [power,Nat.binaryRec'_eq b k h]
    cases b
    · change (power k).evalMap f x ()*(power k).evalMap f x ()=(x ())^(2*k)
      rw [ih,← pow_add,two_mul]
    · change ((power k).evalMap f x ()*(power k).evalMap f x ())*(x ())=(x ())^(2*k+1)
      rw [ih,← pow_add,two_mul,pow_succ]

variable {I E : Type} [Fintype E]

noncomputable def all (k : ℕ) (atPort : E → I) : Circuit R I E :=
  .seq (.bundle (fun j : Fin (Fintype.card E) =>
    .seq (.wiring (fun _ : Unit => .inl (atPort ((Fintype.equivFin E).symm j)))) (power k)))
    (.wiring (fun e => .inl (Fintype.equivFin E e)))

theorem all_cost (k : ℕ) (atPort : E → I) : (all (R:=R) k atPort).gates≤Fintype.card E*(2*k.size) := by
  simp only [all,Circuit.gates,zero_add,add_zero]
  calc
    _≤∑ _j : Fin (Fintype.card E),2*k.size := Finset.sum_le_sum (fun _ _ => cost k)
    _=_ := by simp

theorem all_value (f : R →+* S) (k : ℕ) (atPort : E → I) (x : I → S) (e : E) :
    (all k atPort).evalMap f x e=(x (atPort e))^k := by
  simp only [all,Circuit.evalMap,Wire.evalMap,Sum.elim_inl,value,Equiv.symm_apply_apply]

#print axioms cost
#print axioms value
#print axioms all_cost
#print axioms all_value

end Paper7.PowerCircuit
