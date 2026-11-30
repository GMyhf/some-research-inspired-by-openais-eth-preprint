import Paper7.BooleanExpressions

namespace Paper7.NandInlining

open SharedCircuit

structure Expanded (I : Type) (n m : ℕ) where
  length : ℕ
  body : Program (BoolGate I) length
  old : Fin n → Fin length
  fresh : Fin m → Fin length

variable {I J : Type}

def insert {n m : ℕ} (t : Expanded I n m) (g : BoolGate I t.length) : Expanded I n (m+1) :=
  ⟨t.length+1,.push t.body g,fun i => (t.old i).succ,Fin.cases 0 (fun j => (t.fresh j).succ)⟩

def retain {n m : ℕ} (t : Expanded I n m) (i : Fin n) : Expanded I n (m+1) :=
  ⟨t.length,t.body,t.old,Fin.cases (t.old i) t.fresh⟩

def expand {n : ℕ} (p : Program (BoolGate I) n) (s : J → I ⊕ Fin n) :
    {m : ℕ} → Program (BoolGate J) m → Expanded I n m
  | _, .empty => ⟨n,p,id,Fin.elim0⟩
  | _, .push q g =>
    let t := expand p s q
    match g with
    | .input j => match s j with
      | .inl i => insert t (.input i)
      | .inr i => retain t i
    | .constant b => insert t (.constant b)
    | .nand a b => insert t (.nand (t.fresh a) (t.fresh b))

theorem length {n m : ℕ} (p : Program (BoolGate I) n) (s : J → I ⊕ Fin n)
    (q : Program (BoolGate J) m) : (expand p s q).length≤n+m := by
  induction q with
  | empty => rfl
  | @push m q g ih =>
    cases g with
    | input j => cases h : s j <;> simp only [expand,h,insert,retain] <;> omega
    | constant b => simp only [expand,insert]; omega
    | nand a b => simp only [expand,insert]; omega

theorem correct {n m : ℕ} (p : Program (BoolGate I) n) (s : J → I ⊕ Fin n)
    (q : Program (BoolGate J) m) (x : I → Bool) :
    (∀ i,(expand p s q).body.run (BoolGate.interpret x) ((expand p s q).old i)=
      p.run (BoolGate.interpret x) i) ∧
    (∀ j,(expand p s q).body.run (BoolGate.interpret x) ((expand p s q).fresh j)=
      q.run (BoolGate.interpret (fun j => Sum.elim x (p.run (BoolGate.interpret x)) (s j))) j) := by
  induction q with
  | empty => exact ⟨fun _ => rfl,fun j => j.elim0⟩
  | @push m q g ih =>
    obtain ⟨ho,hf⟩ := ih
    cases g with
    | input j =>
      cases h : s j with
      | inl i =>
        have he : expand p s (.push q (.input j))=insert (expand p s q) (.input i) := by
          simp only [expand,h]
        rw [he]
        refine ⟨ho,?_⟩
        intro k
        refine Fin.cases ?_ (fun a => hf a) k
        change x i=Sum.elim x (p.run (BoolGate.interpret x)) (s j)
        rw [h]
        rfl
      | inr i =>
        have he : expand p s (.push q (.input j))=retain (expand p s q) i := by
          simp only [expand,h]
        rw [he]
        refine ⟨ho,?_⟩
        intro k
        refine Fin.cases ?_ (fun a => hf a) k
        change (expand p s q).body.run (BoolGate.interpret x) ((expand p s q).old i)=
          Sum.elim x (p.run (BoolGate.interpret x)) (s j)
        rw [h]
        exact ho i
    | constant b =>
      refine ⟨ho,?_⟩
      intro k
      exact Fin.cases rfl (fun a => hf a) k
    | nand a b =>
      refine ⟨ho,?_⟩
      intro k
      refine Fin.cases ?_ (fun a => hf a) k
      change (!(_ && _))=(!(_ && _))
      rw [hf a,hf b]

#print axioms length
#print axioms correct

end Paper7.NandInlining
