import Paper7.TruthInlining

/-! Generic finite bundles of true multioutput Boolean circuits and
finite collections of macros reading one shared earlier register state. -/

namespace Paper7.TruthCollections

open SharedCircuit TruthComposition
open scoped BigOperators

variable {I J : Type}

structure Multi (I J : Type) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  out : J → Fin length

def bundle : (k : ℕ) → (Fin k → Multi I J) → Multi I (Fin k × J)
  | 0, _ => ⟨0,.empty,fun a => a.1.elim0⟩
  | k+1, cs =>
    let p := bundle k (fun i => cs i.succ)
    let t := append p.body (cs 0).body
    ⟨t.length,t.body,fun a => Fin.cases (t.fresh ((cs 0).out a.2))
      (fun i => t.old (p.out (i,a.2))) a.1⟩

theorem bundle_length (k : ℕ) (cs : Fin k → Multi I J) :
    (bundle k cs).length=∑ i, (cs i).length := by
  induction k with
  | zero => simp [bundle]
  | succ k ih => simp [bundle,append_length,ih,Fin.sum_univ_succ,Nat.add_comm]

theorem bundle_value (k : ℕ) (cs : Fin k → Multi I J) (x : I → Bool) (i : Fin k) (j : J) :
    (bundle k cs).body.run (TruthCNF.Gate.value x) ((bundle k cs).out (i,j))=
      (cs i).body.run (TruthCNF.Gate.value x) ((cs i).out j) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    have hh := append_correct (bundle k (fun i => cs i.succ)).body (cs 0).body x
    refine Fin.cases ?_ (fun a => ?_) i
    · exact hh.2 _
    · exact (hh.1 _).trans (ih (fun i => cs i.succ) a)

structure Macros (I : Type) (n k : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  old : Fin n → Fin length
  out : Fin k → Fin length

def macros {n : ℕ} (p : Program (TruthCNF.Gate I) n) :
    (k : ℕ) → (Fin k → Circuit (I ⊕ Fin n)) → Macros I n k
  | 0, _ => ⟨n,p,id,Fin.elim0⟩
  | k+1, cs =>
    let t := macros p k (fun i => cs i.succ)
    let a := TruthInlining.expand t.body (Sum.elim Sum.inl (fun i => Sum.inr (t.old i))) (cs 0).body
    ⟨a.length,a.body,fun i => a.old (t.old i),
      Fin.cases (a.fresh (cs 0).output) (fun i => a.old (t.out i))⟩

theorem macros_length {n : ℕ} (p : Program (TruthCNF.Gate I) n) (k : ℕ)
    (cs : Fin k → Circuit (I ⊕ Fin n)) : (macros p k cs).length=n+∑ i, (cs i).length := by
  induction k with
  | zero => simp [macros]
  | succ k ih => simp [macros,TruthInlining.expand_length,ih,Fin.sum_univ_succ,Nat.add_comm,Nat.add_left_comm]

theorem macros_value {n : ℕ} (p : Program (TruthCNF.Gate I) n) (k : ℕ)
    (cs : Fin k → Circuit (I ⊕ Fin n)) (x : I → Bool) :
    (∀ i, (macros p k cs).body.run (TruthCNF.Gate.value x) ((macros p k cs).old i)=
      p.run (TruthCNF.Gate.value x) i) ∧
    (∀ i, (macros p k cs).body.run (TruthCNF.Gate.value x) ((macros p k cs).out i)=
      (cs i).eval (Sum.elim x (p.run (TruthCNF.Gate.value x)))) := by
  induction k with
  | zero => exact ⟨fun _ => rfl,fun i => i.elim0⟩
  | succ k ih =>
    let t := macros p k (fun i => cs i.succ)
    obtain ⟨ho,hv⟩ := ih (fun i => cs i.succ)
    have hh := TruthInlining.expand_correct t.body
      (Sum.elim Sum.inl (fun i => Sum.inr (t.old i))) (cs 0).body x
    refine ⟨fun i => (hh.1 _).trans (ho i),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => (hh.1 _).trans (hv j)) i
    apply (hh.2 _).trans
    change (cs 0).eval (fun j : I ⊕ Fin n =>
      Sum.elim x (t.body.run (TruthCNF.Gate.value x))
        (Sum.elim Sum.inl (fun i => Sum.inr (t.old i)) j))=_
    congr 1
    funext v
    cases v with
    | inl j => rfl
    | inr j => exact ho j

#print axioms bundle_length
#print axioms bundle_value
#print axioms macros_length
#print axioms macros_value

end Paper7.TruthCollections
