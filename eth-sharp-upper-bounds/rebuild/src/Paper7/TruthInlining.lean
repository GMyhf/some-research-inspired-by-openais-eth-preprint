import Paper7.TruthComposition
import Mathlib.Algebra.BigOperators.Fin

namespace Paper7.TruthInlining

open SharedCircuit TruthComposition

variable {I J : Type}

def gate {n m l : ℕ} (s : J → I ⊕ Fin n) (old : Fin n → Fin l)
    (fresh : Fin m → Fin l) : TruthCNF.Gate J m → TruthCNF.Gate I l
  | .input j => match s j with
    | .inl i => .input i
    | .inr i => .binary (fun a _ => a) (old i) (old i)
  | .constant b => .constant b
  | .binary op a b => .binary op (fresh a) (fresh b)

theorem gate_value {n m l : ℕ} (s : J → I ⊕ Fin n) (old : Fin n → Fin l)
    (fresh : Fin m → Fin l) (g : TruthCNF.Gate J m) (x : I → Bool) (v : Fin l → Bool) :
    (gate s old fresh g).value x v=
      g.value (fun j => Sum.elim x (v ∘ old) (s j)) (v ∘ fresh) := by
  cases g with
  | input j => cases h : s j <;> simp [gate,TruthCNF.Gate.value,h]
  | constant => rfl
  | binary => rfl

def expand {n : ℕ} (p : Program (TruthCNF.Gate I) n) (s : J → I ⊕ Fin n) :
    {m : ℕ} → Program (TruthCNF.Gate J) m → Appended I n m
  | _, .empty => ⟨n,p,id,Fin.elim0⟩
  | _, .push q g =>
    let t := expand p s q
    ⟨t.length+1,.push t.body (gate s t.old t.fresh g),fun i => (t.old i).succ,
      Fin.cases 0 (fun i => (t.fresh i).succ)⟩

theorem expand_length {n m : ℕ} (p : Program (TruthCNF.Gate I) n)
    (s : J → I ⊕ Fin n) (q : Program (TruthCNF.Gate J) m) : (expand p s q).length=n+m := by
  induction q with
  | empty => rfl
  | push q g ih => simp only [expand,ih]; omega

theorem expand_correct {n m : ℕ} (p : Program (TruthCNF.Gate I) n)
    (s : J → I ⊕ Fin n) (q : Program (TruthCNF.Gate J) m) (x : I → Bool) :
    (∀ i, (expand p s q).body.run (TruthCNF.Gate.value x) ((expand p s q).old i)=
      p.run (TruthCNF.Gate.value x) i) ∧
    (∀ i, (expand p s q).body.run (TruthCNF.Gate.value x) ((expand p s q).fresh i)=
      q.run (TruthCNF.Gate.value (fun j => Sum.elim x (p.run (TruthCNF.Gate.value x)) (s j))) i) := by
  induction q with
  | empty => exact ⟨fun _ => rfl,fun i => Fin.elim0 i⟩
  | push q g ih =>
    obtain ⟨ho,hn⟩ := ih
    refine ⟨ho,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => hn j) i
    change (gate s (expand p s q).old (expand p s q).fresh g).value x
      ((expand p s q).body.run (TruthCNF.Gate.value x))=_
    rw [gate_value]
    have he := funext ho
    have hf := funext hn
    change (expand p s q).body.run (TruthCNF.Gate.value x) ∘ (expand p s q).old=
      p.run (TruthCNF.Gate.value x) at he
    change (expand p s q).body.run (TruthCNF.Gate.value x) ∘ (expand p s q).fresh=_ at hf
    rw [he,hf]
    rfl

structure Bundle (I : Type) (k : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  outputs : Fin k → Fin length

def bundle : (k : ℕ) → (Fin k → Circuit I) → Bundle I k
  | 0, _ => ⟨0,.empty,Fin.elim0⟩
  | k+1, f =>
    let t := bundle k (fun i => f i.succ)
    let a := append t.body (f 0).body
    ⟨a.length,a.body,Fin.cases (a.fresh (f 0).output) (fun i => a.old (t.outputs i))⟩

theorem bundle_length (k : ℕ) (f : Fin k → Circuit I) :
    (bundle k f).length=∑ i, (f i).length := by
  induction k with
  | zero => simp [bundle]
  | succ k ih => simp [bundle,append_length,ih,Fin.sum_univ_succ,Nat.add_comm]

theorem bundle_correct (k : ℕ) (f : Fin k → Circuit I) (x : I → Bool) (i : Fin k) :
    (bundle k f).body.run (TruthCNF.Gate.value x) ((bundle k f).outputs i)=(f i).eval x := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    let t := bundle k (fun j => f j.succ)
    have hh := append_correct t.body (f 0).body x
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hh.2 (f 0).output
    · exact (hh.1 (t.outputs j)).trans (ih (fun j => f j.succ) j)

#print axioms expand_length
#print axioms expand_correct
#print axioms bundle_length
#print axioms bundle_correct

end Paper7.TruthInlining
