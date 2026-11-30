import Paper7.AlgebraBalancedProgram

/-! Semantic composition of actual indexed binary DAGs. The witnesses are
programs with free affine leaves, including computations with arbitrarily
many outputs and arbitrary fanout. -/

namespace Paper7.BalancedFactors.BinarySharing

open SharedCircuit MvPolynomial Finset
open scoped BigOperators

variable {G K D I J O : Type} [Field K]

abbrev Leaves (G K : Type) [Field K] := AffineLeaf G K

def Known (x : I → Poly G K) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (_ : n≤c) (p : Program (Node (Leaves G K)) n) (r : I → Ref (Leaves G K) n),
    ∀ i,(r i).value Subtype.val (p.run (Node.value Subtype.val))=x i

def Reach (x : I → Poly G K) (a : Poly G K) : Prop := (∃i,x i=a) ∨ a.totalDegree≤1

private theorem ref_of_reach {x : I → Poly G K} {n : ℕ} {v : Fin n → Poly G K}
    (r : I → Ref (Leaves G K) n) (hr : ∀i,(r i).value Subtype.val v=x i)
    {a : Poly G K} (ha : Reach x a) : ∃w : Ref (Leaves G K) n,w.value Subtype.val v=a := by
  rcases ha with ⟨i,rfl⟩ | h
  · exact ⟨r i,hr i⟩
  · exact ⟨.leaf ⟨a,h⟩,rfl⟩

theorem select {x : I → Poly G K} {y : O → Poly G K} {c : ℕ}
    (hx : Known x c) (hy : ∀o,Reach x (y o)) : Known y c := by
  obtain ⟨n,hn,p,r,hr⟩ := hx
  choose z hz using fun o => ref_of_reach r hr (hy o)
  exact ⟨n,hn,p,z,hz⟩

theorem weaken {x : I → Poly G K} {a b : ℕ} (hx : Known x a) (h : a≤b) : Known x b := by
  obtain ⟨n,hn,p,r,hr⟩ := hx
  exact ⟨n,hn.trans h,p,r,hr⟩

/-- The output tuple can be appended to every state carrying arbitrary
additional wires. Earlier computations survive and cost is charged once. -/
def Extends (x : I → Poly G K) (y : O → Poly G K) (a : ℕ) : Prop :=
  ∀ (D : Type) (n : ℕ) (d : D → Poly G K), Known (Sum.elim d x) n → Known (Sum.elim d y) (n+a)

theorem free {x : I → Poly G K} {y : O → Poly G K} (h : ∀o,Reach x (y o)) : Extends x y 0 := by
  intro D n d hx
  rw [Nat.add_zero]
  apply select hx
  rintro (j|o)
  · exact Or.inl ⟨.inl j,rfl⟩
  · rcases h o with ⟨i,hh⟩ | hh
    · exact Or.inl ⟨.inr i,hh⟩
    · exact Or.inr hh

theorem relax {x : I → Poly G K} {y : O → Poly G K} {a b : ℕ} (h : Extends x y a) (hab : a≤b) :
    Extends x y b := fun _ _ d hx => weaken (h _ _ d hx) (Nat.add_le_add_left hab _)

theorem thenDo {x : I → Poly G K} {y : J → Poly G K} {z : O → Poly G K} {a b : ℕ}
    (h : Extends x y a) (h' : Extends y z b) : Extends x z (a+b) := by
  intro D n d hx
  simpa only [Nat.add_assoc] using h' _ _ d (h _ _ d hx)

theorem together {x : I → Poly G K} {y : J → Poly G K} {z : O → Poly G K} {a b : ℕ}
    (h : Extends x y a) (h' : Extends x z b) : Extends x (Sum.elim y z) (a+b) := by
  intro D n d hx
  have start : Known (Sum.elim (Sum.elim d x) x) n := by
    apply select hx
    rintro (v|i)
    · exact Or.inl ⟨v,rfl⟩
    · exact Or.inl ⟨.inr i,rfl⟩
  have first := h _ _ (Sum.elim d x) start
  have mid : Known (Sum.elim (Sum.elim d y) x) (n+a) := by
    apply select first
    rintro ((j|o)|i)
    · exact Or.inl ⟨.inl (.inl j),rfl⟩
    · exact Or.inl ⟨.inr o,rfl⟩
    · exact Or.inl ⟨.inl (.inr i),rfl⟩
  have last := h' _ _ (Sum.elim d y) mid
  rw [←Nat.add_assoc]
  apply select last
  rintro (j|o|i)
  · exact Or.inl ⟨.inl (.inl j),rfl⟩
  · exact Or.inl ⟨.inl (.inr o),rfl⟩
  · exact Or.inl ⟨.inr i,rfl⟩

private def lift {A : Type} {n : ℕ} : Ref A n → Ref A (n+1)
  | .leaf a => .leaf a
  | .gate i => .gate i.succ

private theorem lift_value {A : Type} {n : ℕ} (f : A → Poly G K) (v : Fin n → Poly G K)
    (z : Poly G K) (w : Ref A n) : (lift w).value f (Fin.cases z v)=w.value f v := by cases w <;> rfl

/-- One real arithmetic gate appended to the previous program. -/
theorem operation (op : Binary) {x : I → Poly G K} {a b : Poly G K}
    (ha : Reach x a) (hb : Reach x b) : Extends x (fun _:Unit => op.value a b) 1 := by
  intro D c d hx
  obtain ⟨n,hn,p,r,hr⟩ := hx
  let v := p.run (Node.value Subtype.val)
  have toRef {z : Poly G K} (h : Reach x z) : ∃w : Ref (Leaves G K) n,w.value Subtype.val v=z :=
    ref_of_reach (fun i => r (.inr i)) (fun i => hr (.inr i)) h
  obtain ⟨u,hu⟩ := toRef ha
  obtain ⟨w,hw⟩ := toRef hb
  let gate : Node (Leaves G K) n := ⟨op,u,w⟩
  refine ⟨n+1,by omega,p.push gate,Sum.elim (fun i => lift (r (.inl i))) (fun _ => .gate 0),?_⟩
  rintro (i|_)
  · exact (lift_value _ v _ _).trans (hr (.inl i))
  · change op.value (u.value Subtype.val v) (w.value Subtype.val v)=_
    rw [hu,hw]; rfl

theorem combine (op : Binary) {x : I → Poly G K} {a b : Poly G K} {l r : ℕ}
    (h : Extends x (fun _:Unit => a) l) (h' : Extends x (fun _:Unit => b) r) :
    Extends x (fun _:Unit => op.value a b) (l+r+1) :=
  thenDo (together h h') (operation op (Or.inl ⟨.inl (),rfl⟩) (Or.inl ⟨.inr (),rfl⟩))

theorem bundle {x : I → Poly G K} (n : ℕ) (y : Fin n → Poly G K) (c : Fin n → ℕ)
    (h : ∀ i,Extends x (fun _:Unit => y i) (c i)) : Extends x y (∑i,c i) := by
  induction n with
  | zero => simpa using (free (x:=x) (y:=y) fun z => z.elim0)
  | succ n ih =>
    have a := together (h 0) (ih (fun i => y i.succ) (fun i => c i.succ) (fun i => h i.succ))
    rw [Fin.sum_univ_succ]
    apply (show (c 0+∑i:Fin n,c i.succ)+0=c 0+∑i:Fin n,c i.succ by omega) ▸ thenDo a
    apply free
    intro j
    refine Fin.cases (Or.inl ⟨.inl (),rfl⟩) (fun i => Or.inl ⟨.inr i,rfl⟩) j

theorem sum (x : I → Poly G K) (n : ℕ) (y : Fin n → Poly G K) (c : Fin n → ℕ)
    (h : ∀i,Extends x (fun _:Unit => y i) (c i)) :
    Extends x (fun _:Unit => ∑i,y i) ((∑i,c i)+n) := by
  induction n with
  | zero => simpa using (free (x:=x) (y:=fun _:Unit => (0:Poly G K)) (fun _ => Or.inr (by simp)))
  | succ n ih =>
    have a := combine .add (h 0) (ih (fun i => y i.succ) (fun i => c i.succ) (fun i => h i.succ))
    simpa [Binary.value,Fin.sum_univ_succ,Nat.add_assoc] using a

#print axioms select
#print axioms free
#print axioms together
#print axioms operation
#print axioms bundle
#print axioms sum

end Paper7.BalancedFactors.BinarySharing
