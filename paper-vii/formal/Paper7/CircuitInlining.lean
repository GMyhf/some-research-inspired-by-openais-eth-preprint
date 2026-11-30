import Paper7.HomogeneousCompilation

/-! Every macro comes with an actual arithmetic circuit on inputs and earlier
registers. Inlining retains all prior outputs and charges each macro once. -/

namespace Paper7.CircuitInlining

open SharedCircuit TreeDescent

variable {I : Type} {R S : Type*} [CommRing R] [CommRing S]

abbrev Macro (I : Type) (R : Type*) (n : ℕ) := Circuit R (I ⊕ Fin n) Unit

def interpretation (f : R →+* S) (x : I → S) {n : ℕ}
    (g : Macro I R n) (old : Fin n → S) : S :=
  g.evalMap f (Sum.elim x old) ()

def budget : {n : ℕ} → Program (Macro I R) n → ℕ
  | _, .empty => 0
  | _, .push p g => budget p+g.gates

def append {n : ℕ} (g : Macro I R n) : Circuit R (I ⊕ Fin n) (I ⊕ Fin (n+1)) :=
  .seq (.par (.wiring fun i => .inl i) g)
    (.wiring fun z => match z with
      | .inl i => .inl (.inl (.inl i))
      | .inr j => Fin.cases (.inl (.inr ()))
          (fun k => .inl (.inl (.inr k))) j)

def inline : {n : ℕ} → Program (Macro I R) n → Circuit R I (I ⊕ Fin n)
  | _, .empty => .wiring (fun z => match z with
      | .inl i => .inl i
      | .inr j => j.elim0)
  | _, .push p g => .seq (inline p) (append g)

omit [CommRing R] in
theorem inline_cost {n : ℕ} (p : Program (Macro I R) n) : (inline p).gates=budget p := by
  induction p with
  | empty => rfl
  | push p g ih => simp only [inline,Circuit.gates,append,zero_add,add_zero,budget,ih]

theorem append_values (f : R →+* S) {n : ℕ} (g : Macro I R n)
    (x : I → S) (old : Fin n → S) :
    (append g).evalMap f (Sum.elim x old)=
      Sum.elim x (Fin.cases (interpretation f x g old) old) := by
  funext z
  cases z with
  | inl i => rfl
  | inr j => refine Fin.cases rfl (fun _ => rfl) j

theorem inline_values (f : R →+* S) {n : ℕ} (p : Program (Macro I R) n) (x : I → S) :
    (inline p).evalMap f x=Sum.elim x (p.run (interpretation f x)) := by
  induction p with
  | empty =>
    funext z
    cases z with
    | inl i => rfl
    | inr j => exact j.elim0
  | push p g ih =>
    change (append g).evalMap f ((inline p).evalMap f x)=_
    rw [ih,append_values]
    rfl

def select {n : ℕ} (p : Program (Macro I R) n) (o : Fin n) : Circuit R I Unit :=
  .seq (inline p) (.wiring fun _ => .inl (.inr o))

omit [CommRing R] in
theorem select_cost {n : ℕ} (p : Program (Macro I R) n) (o : Fin n) :
    (select p o).gates=budget p := by simp [select,Circuit.gates,inline_cost]

theorem select_values (f : R →+* S) {n : ℕ} (p : Program (Macro I R) n)
    (o : Fin n) (x : I → S) :
    (select p o).evalMap f x ()=p.run (interpretation f x) o := by
  change (inline p).evalMap f x (.inr o)=_
  rw [inline_values]
  rfl

/-- A single common scalar circuit, valid in every coefficient algebra by
its actual macro implementations, with precisely their total gate charge. -/
theorem costed_symbolic_inlining {n : ℕ} (p : Program (Macro I R) n) (o : Fin n) :
    ∃ c : Circuit R I Unit, c.gates=budget p ∧
      ∀ (S : Type*) [CommRing S] (f : R →+* S) (x : I → S),
        c.evalMap f x ()=p.run (interpretation f x) o := by
  exact ⟨select p o,select_cost p o,fun _ _ f x => select_values f p o x⟩

#print axioms inline_cost
#print axioms inline_values
#print axioms costed_symbolic_inlining

end Paper7.CircuitInlining
