import Paper7.TruthCNF
import Paper7.FiniteThreshold

/-! A real shared ripple incrementer, including its overflow bit. All word
bits are most-significant first, as in the binary clock semantics. -/

namespace Paper7.ClockIncrement

open SharedCircuit TruthCNF FiniteThreshold

def increment : {k : ℕ} → (Fin k → Bool) → (Fin k → Bool)×Bool
  | 0, _ => (Fin.elim0,true)
  | _+1, x =>
    let t := increment (fun i => x i.succ)
    (Fin.cases (Bool.xor (x 0) t.2) t.1,(x 0)&&t.2)

theorem numeric {k : ℕ} (x : Fin k → Bool) :
    number (increment x).1+(if (increment x).2 then 2^k else 0)=number x+1 := by
  induction k with
  | zero => simp [increment,number]
  | succ k ih =>
    have ht := ih (fun i => x i.succ)
    change (if Bool.xor (x 0) (increment (fun i => x i.succ)).2 then 2^k else 0)+
      number (increment (fun i => x i.succ)).1+
      (if (x 0)&&(increment (fun i => x i.succ)).2 then 2^(k+1) else 0)=
      (if x 0 then 2^k else 0)+number (fun i => x i.succ)+1
    cases hx : x 0 <;> cases hc : (increment (fun i => x i.succ)).2 <;>
      simp [hc,Nat.pow_succ] at ht ⊢ <;> omega

theorem no_overflow_iff {k : ℕ} (a b : Fin k → Bool) :
    (increment a).2=false ∧ (increment a).1=b ↔ number b=number a+1 := by
  have hv := numeric a
  have ha := number_lt a
  have hb := number_lt b
  constructor
  · rintro ⟨hc,hs⟩
    simpa only [hc,Bool.false_eq_true,if_false,Nat.add_zero,hs] using hv
  · intro he
    have hc : (increment a).2=false := by
      cases h : (increment a).2
      · rfl
      · simp only [h,ite_true] at hv
        omega
    refine ⟨hc,number_injective k ?_⟩
    simpa only [hc,Bool.false_eq_true,if_false,Nat.add_zero,← he] using hv

structure Built (I : Type) (n k : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  old : Fin n → Fin length
  bits : Fin k → Fin length
  carry : Fin length

variable {I : Type}

def build : (k : ℕ) → {n : ℕ} → (p : Program (TruthCNF.Gate I) n) →
    (bits : Fin k → Fin n) → Built I n k
  | 0, _, p, _ => ⟨_,.push p (.constant true),Fin.succ,Fin.elim0,0⟩
  | k+1, _, p, bits =>
    let t := build k p (fun i => bits i.succ)
    ⟨_,.push (.push t.body (.binary Bool.xor (t.old (bits 0)) t.carry))
        (.binary (· && ·) (t.old (bits 0)).succ t.carry.succ),
      fun i => (t.old i).succ.succ,Fin.cases 1 (fun i => (t.bits i).succ.succ),0⟩

theorem build_length (k : ℕ) {n : ℕ} (p : Program (TruthCNF.Gate I) n) (bits : Fin k → Fin n) :
    (build k p bits).length=n+2*k+1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [build,ih]; omega

theorem build_correct (k : ℕ) {n : ℕ} (p : Program (TruthCNF.Gate I) n)
    (bits : Fin k → Fin n) (x : I → Bool) :
    (∀ i, (build k p bits).body.run (TruthCNF.Gate.value x) ((build k p bits).old i)=
      p.run (TruthCNF.Gate.value x) i) ∧
    (∀ i, (build k p bits).body.run (TruthCNF.Gate.value x) ((build k p bits).bits i)=
      (increment (fun j => p.run (TruthCNF.Gate.value x) (bits j))).1 i) ∧
    (build k p bits).body.run (TruthCNF.Gate.value x) (build k p bits).carry=
      (increment (fun j => p.run (TruthCNF.Gate.value x) (bits j))).2 := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => rfl,fun i => Fin.elim0 i,rfl⟩
  | succ k ih =>
    obtain ⟨ho,hs,hc⟩ := ih p (fun i => bits i.succ)
    refine ⟨?_,?_,?_⟩
    · intro i
      exact ho i
    · intro i
      refine Fin.cases ?_ (fun j => hs j) i
      change Bool.xor ((build k p (fun i => bits i.succ)).body.run (TruthCNF.Gate.value x)
          ((build k p (fun i => bits i.succ)).old (bits 0)))
        ((build k p (fun i => bits i.succ)).body.run (TruthCNF.Gate.value x)
          (build k p (fun i => bits i.succ)).carry)=_
      rw [ho,hc]
      rfl
    · change (((build k p (fun i => bits i.succ)).body.run (TruthCNF.Gate.value x)
          ((build k p (fun i => bits i.succ)).old (bits 0))) &&
        ((build k p (fun i => bits i.succ)).body.run (TruthCNF.Gate.value x)
          (build k p (fun i => bits i.succ)).carry))=_
      rw [ho,hc]
      rfl

def load : (k : ℕ) → (Fin k → I) → Program (TruthCNF.Gate I) k
  | 0, _ => .empty
  | k+1, f => .push (load k (fun i => f i.succ)) (.input (f 0))

theorem load_correct (k : ℕ) (f : Fin k → I) (x : I → Bool) :
    (load k f).run (TruthCNF.Gate.value x)=fun i => x (f i) := by
  induction k with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun i => f i.succ)) j

#print axioms numeric
#print axioms no_overflow_iff
#print axioms build_length
#print axioms build_correct
#print axioms load_correct

end Paper7.ClockIncrement
