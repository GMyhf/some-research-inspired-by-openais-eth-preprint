import Paper7.ClockIncrement
import Paper7.TruthComposition

namespace Paper7.ClockTest

open SharedCircuit TruthCNF TruthComposition FiniteThreshold

variable {I : Type}

structure Checked (I : Type) (n : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  old : Fin n → Fin length
  output : Fin length

/-- Compare the stored increment result with actual input bits, maintaining
one shared accumulator initialized by the negated overflow bit. -/
def equal : (k : ℕ) → {n : ℕ} → (p : Program (TruthCNF.Gate I) n) →
    (bits : Fin k → Fin n) → (other : Fin k → I) → Fin n → Checked I n
  | 0, _, p, _, _, acc => ⟨_,p,id,acc⟩
  | k+1, _, p, bits, other, acc =>
    let q := Program.push (Program.push (Program.push p (.input (other 0)))
      (.binary (· == ·) (bits 0).succ 0)) (.binary (· && ·) acc.succ.succ 0)
    let t := equal k q (fun i => (bits i.succ).succ.succ.succ) (fun i => other i.succ) 0
    ⟨_,t.body,fun i => t.old i.succ.succ.succ,t.output⟩

theorem equal_length (k : ℕ) {n : ℕ} (p : Program (TruthCNF.Gate I) n)
    (bits : Fin k → Fin n) (other : Fin k → I) (acc : Fin n) :
    (equal k p bits other acc).length=n+3*k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [equal,ih]; omega

theorem equal_correct (k : ℕ) {n : ℕ} (p : Program (TruthCNF.Gate I) n)
    (bits : Fin k → Fin n) (other : Fin k → I) (acc : Fin n) (x : I → Bool) :
    (∀ i, (equal k p bits other acc).body.run (TruthCNF.Gate.value x)
      ((equal k p bits other acc).old i)=p.run (TruthCNF.Gate.value x) i) ∧
    ((equal k p bits other acc).body.run (TruthCNF.Gate.value x)
      (equal k p bits other acc).output=true ↔
      p.run (TruthCNF.Gate.value x) acc=true ∧
        ∀ i, p.run (TruthCNF.Gate.value x) (bits i)=x (other i)) := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => rfl,by simp [equal]⟩
  | succ k ih =>
    let q := Program.push (Program.push (Program.push p (.input (other 0)))
      (.binary (· == ·) (bits 0).succ 0)) (.binary (· && ·) acc.succ.succ 0)
    obtain ⟨ho,hv⟩ := ih q (fun i => (bits i.succ).succ.succ.succ) (fun i => other i.succ) 0
    refine ⟨fun i => ho i.succ.succ.succ,?_⟩
    change (equal k q (fun i => (bits i.succ).succ.succ.succ) (fun i => other i.succ) 0).body.run
      (TruthCNF.Gate.value x)
        (equal k q (fun i => (bits i.succ).succ.succ.succ) (fun i => other i.succ) 0).output=true ↔ _
    rw [hv]
    simp only [q,Program.run,Fin.cases_zero,Fin.cases_succ,TruthCNF.Gate.value,
      Bool.and_eq_true,beq_iff_eq,Fin.forall_fin_succ]
    exact and_assoc

def compile (k : ℕ) (a b : Fin k → I) : Circuit I :=
  let t := ClockIncrement.build k (ClockIncrement.load k a) id
  let p := Program.push t.body (.binary (fun c _ => !c) t.carry t.carry)
  let q := equal k p (fun i => (t.bits i).succ) b 0
  ⟨q.length,q.body,q.output⟩

theorem compile_length (k : ℕ) (a b : Fin k → I) : (compile k a b).length=6*k+2 := by
  simp only [compile,equal_length,ClockIncrement.build_length]
  omega

theorem compile_correct (k : ℕ) (a b : Fin k → I) (x : I → Bool) :
    (compile k a b).eval x=true ↔ number (fun i => x (b i))=number (fun i => x (a i))+1 := by
  let t := ClockIncrement.build k (ClockIncrement.load k a) id
  have ht := ClockIncrement.build_correct k (ClockIncrement.load k a) id x
  have hs : ∀ i, t.body.run (TruthCNF.Gate.value x) (t.bits i)=
      (ClockIncrement.increment (fun j => x (a j))).1 i := by
    intro i
    simpa only [ClockIncrement.load_correct,id_eq] using ht.2.1 i
  have hc : t.body.run (TruthCNF.Gate.value x) t.carry=
      (ClockIncrement.increment (fun j => x (a j))).2 := by
    simpa only [ClockIncrement.load_correct,id_eq] using ht.2.2
  change (equal k (Program.push t.body (.binary (fun c _ => !c) t.carry t.carry))
    (fun i => (t.bits i).succ) b 0).body.run (TruthCNF.Gate.value x)
      (equal k (Program.push t.body (.binary (fun c _ => !c) t.carry t.carry))
        (fun i => (t.bits i).succ) b 0).output=true ↔ _
  rw [(equal_correct k _ _ _ _ x).2]
  simp only [Program.run,Fin.cases_zero,Fin.cases_succ,TruthCNF.Gate.value,hc,hs,
    Bool.not_eq_true']
  rw [← funext_iff]
  exact ClockIncrement.no_overflow_iff _ _

def guarded (k : ℕ) (a b : Fin k → I) (select : I) : Circuit I :=
  let t := compile k a b
  ⟨t.length+2,.push (.push t.body (.input select))
    (.binary (fun selected good => !selected || good) 0 t.output.succ),0⟩

theorem guarded_length (k : ℕ) (a b : Fin k → I) (select : I) :
    (guarded k a b select).length=6*k+4 := by simp [guarded,compile_length]

theorem guarded_correct (k : ℕ) (a b : Fin k → I) (select : I) (x : I → Bool) :
    (guarded k a b select).eval x=true ↔
      x select=true → number (fun i => x (b i))=number (fun i => x (a i))+1 := by
  change ((!x select)||(compile k a b).eval x)=true ↔ _
  cases hx : x select <;> simp [compile_correct]

#print axioms equal_length
#print axioms equal_correct
#print axioms compile_length
#print axioms compile_correct
#print axioms guarded_length
#print axioms guarded_correct

end Paper7.ClockTest
