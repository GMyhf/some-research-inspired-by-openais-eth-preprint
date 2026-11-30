import Paper7.TruthComposition

/-! Append an actual finite parallel layer to a shared Boolean DAG. Every
new gate reads only the preceding state; the original wires remain shared. -/

namespace Paper7.TruthParallel

open SharedCircuit TruthComposition

variable {I : Type} {n : ℕ}

def emit (p : Program (TruthCNF.Gate I) n) :
    (k : ℕ) → (Fin k → TruthCNF.Gate I n) → Appended I n k
  | 0, _ => ⟨n,p,id,Fin.elim0⟩
  | k+1, g =>
    let t := emit p k (fun i => g i.succ)
    ⟨t.length+1,.push t.body (remap t.old (g 0)),fun i => (t.old i).succ,
      Fin.cases 0 (fun i => (t.fresh i).succ)⟩

theorem length (p : Program (TruthCNF.Gate I) n) (k : ℕ) (g : Fin k → TruthCNF.Gate I n) :
    (emit p k g).length=n+k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [emit,ih]; omega

theorem correct (p : Program (TruthCNF.Gate I) n) (k : ℕ)
    (g : Fin k → TruthCNF.Gate I n) (x : I → Bool) :
    (∀ i, (emit p k g).body.run (TruthCNF.Gate.value x) ((emit p k g).old i)=
      p.run (TruthCNF.Gate.value x) i) ∧
    (∀ i, (emit p k g).body.run (TruthCNF.Gate.value x) ((emit p k g).fresh i)=
      (g i).value x (p.run (TruthCNF.Gate.value x))) := by
  induction k with
  | zero => exact ⟨fun _ => rfl,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨ho,hn⟩ := ih (fun i => g i.succ)
    refine ⟨ho,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => hn j) i
    change (remap (emit p k (fun i => g i.succ)).old (g 0)).value x _=_
    rw [remap_value]
    have he := funext ho
    change (emit p k (fun i => g i.succ)).body.run (TruthCNF.Gate.value x) ∘
      (emit p k (fun i => g i.succ)).old=p.run (TruthCNF.Gate.value x) at he
    rw [he]

#print axioms length
#print axioms correct

theorem fresh_injective (p : Program (TruthCNF.Gate I) n) (k : ℕ)
    (g : Fin k → TruthCNF.Gate I n) : Function.Injective (emit p k g).fresh := by
  induction k with
  | zero => intro i; exact i.elim0
  | succ k ih =>
    intro a b h
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b => exact (Fin.succ_ne_zero _ h.symm).elim
    | succ a =>
      induction b using Fin.cases with
      | zero => exact (Fin.succ_ne_zero _ h).elim
      | succ b =>
        exact congrArg Fin.succ (ih (fun i => g i.succ) (Fin.succ_injective _ h))

#print axioms fresh_injective

end Paper7.TruthParallel
