import Paper7.AlgebraBalancedProgram

/-! Finite binary circuit topologies with ordinary variable/scalar inputs.
Each scalar occurrence has an independent parameter, one for each input
edge of a gate and one possible scalar output. Repeated references have
their usual shared-register meaning. -/

namespace Paper7.NativeTopology

open BalancedFactors SharedCircuit MvPolynomial

abbrev Slot (n : ℕ) := (Fin n × Bool) ⊕ Unit
abbrev Form (m : ℕ) := Fin m ⊕ Unit
abbrev Bare (m : ℕ) (R : Type) := Fin m ⊕ R

structure Shape (m n : ℕ) where
  program : Program (Node (Form m)) n
  output : Ref (Form m) n

private instance : Finite Binary := Finite.of_injective (fun | Binary.add => (0:Fin 3) | .sub => 1 | .mul => 2)
  (fun a b h => by cases a <;> cases b <;> first | rfl | exact False.elim (by simpa using congrArg Fin.val h))

private instance [Finite A] (n : ℕ) : Finite (Ref A n) :=
  Finite.of_injective (fun w => match w with | Ref.leaf a => Sum.inl a | Ref.gate i => Sum.inr i)
    (fun a b h => by cases a <;> cases b <;> simp_all)

private instance [Finite A] (n : ℕ) : Finite (Node A n) :=
  Finite.of_injective (fun g => (g.op,g.left,g.right)) (fun ⟨a,b,c⟩ ⟨x,y,z⟩ h => by simpa using h)

private instance programFinite (m : ℕ) : (n : ℕ) → Finite (Program (Node (Form m)) n)
  | 0 => Finite.of_injective (fun _ => ()) (fun p q _ => by cases p; cases q; rfl)
  | n+1 => by
    letI := programFinite m n
    let split : Program (Node (Form m)) (n+1) → Program (Node (Form m)) n × Node (Form m) n
      | .push p g => (p,g)
    exact Finite.of_injective split (fun p q h => by cases p; cases q; simpa [split] using h)

instance (m n : ℕ) : Finite (Shape m n) :=
  Finite.of_injective (fun g => (g.program,g.output)) (fun ⟨a,b⟩ ⟨x,y⟩ h => by simpa using h)

abbrev Shapes (m T : ℕ) := (n : Fin (T+1)) × Shape m n.val

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

def registers (x : Fin m → R) : {n : ℕ} → Program (Node (Form m)) n →
    (Fin n → Bool → R) → Fin n → R
  | _,.empty,_ => Fin.elim0
  | _,.push p g,t =>
    let old := registers x p (fun i => t i.succ)
    Fin.cases (g.op.value (g.left.value (Sum.elim x (fun _ => t 0 false)) old)
      (g.right.value (Sum.elim x (fun _ => t 0 true)) old)) old

def run (g : Shape m n) (x : Fin m → R) (t : Slot n → R) : R :=
  g.output.value (Sum.elim x (fun _ => t (.inr ()))) (registers x g.program (fun i b => t (.inl (i,b))))

private theorem ref_natural {A : Type} (φ : R →+* S) (a : A → R) (v : Fin n → R) (r : Ref A n) :
    φ (r.value a v)=r.value (φ ∘ a) (φ ∘ v) := by cases r <;> rfl

private theorem binary_natural (φ : R →+* S) (op : Binary) (a b : R) :
    φ (op.value a b)=op.value (φ a) (φ b) := by cases op <;> simp [Binary.value]

private theorem registers_natural (φ : R →+* S) (x : Fin m → R) {n : ℕ} (p : Program (Node (Form m)) n)
    (t : Fin n → Bool → R) (i : Fin n) :
    φ (registers x p t i)=registers (φ ∘ x) p (fun i b => φ (t i b)) i := by
  induction p with
  | empty => exact i.elim0
  | @push n p g ih =>
    cases i using Fin.cases with
    | succ i => exact ih _ i
    | zero =>
      change φ (g.op.value _ _) = g.op.value _ _
      rw [binary_natural,ref_natural,ref_natural]
      have old : φ ∘ registers x p (fun i => t i.succ)=registers (φ ∘ x) p (fun i b => φ (t i.succ b)) := funext (ih _)
      have val (b : Bool) : φ ∘ Sum.elim x (fun _:Unit => t 0 b)=Sum.elim (φ ∘ x) (fun _ => φ (t 0 b)) := by
        funext z; cases z <;> rfl
      rw [old,val,val]

theorem run_natural (φ : R →+* S) (g : Shape m n) (x : Fin m → R) (t : Slot n → R) :
    φ (run g x t)=run g (φ ∘ x) (φ ∘ t) := by
  unfold run
  rw [ref_natural]
  have inputs : φ ∘ Sum.elim x (fun _:Unit => t (.inr ()))=Sum.elim (φ ∘ x) (fun _ => φ (t (.inr ()))) := by
    funext a; cases a <;> rfl
  rw [inputs]
  congr 1
  exact funext (registers_natural φ x _ _)

noncomputable def polynomial (g : Shape m n) (t : Slot n → R) : MvPolynomial (Fin m) R :=
  run g X (C ∘ t)

noncomputable def parameter (g : Shape m n) (u : Fin m →₀ ℕ) : MvPolynomial (Slot n) ℚ :=
  coeff u (polynomial g (X : Slot n → MvPolynomial (Slot n) ℚ))

/-- Every output coefficient is a literal rational-coefficient polynomial
in the finite scalar parameters, uniformly under field extension. -/
theorem parameter_eval {K : Type} [Field K] [Algebra ℚ K] (g : Shape m n) (t : Slot n → K) (u : Fin m →₀ ℕ) :
    aeval t (parameter g u)=coeff u (polynomial g t) := by
  let φ := (aeval t : MvPolynomial (Slot n) ℚ →ₐ[ℚ] K).toRingHom
  change φ (coeff u (polynomial g X))=_
  rw [←coeff_map]
  unfold polynomial
  rw [run_natural]
  have hx : (map φ) ∘ (X : Fin m → MvPolynomial (Fin m) (MvPolynomial (Slot n) ℚ))=X := by funext i; simp
  have ht : (map φ : MvPolynomial (Fin m) (MvPolynomial (Slot n) ℚ) →+* _) ∘ (C ∘ X)=C ∘ t := by
    funext i; simp [φ]
  rw [hx,ht]

private def eraseRef (r : Ref (Bare m R) n) : Ref (Form m) n := match r with
  | .gate i => .gate i
  | .leaf (.inl i) => .leaf (.inl i)
  | .leaf (.inr _) => .leaf (.inr ())

private def constant (r : Ref (Bare m R) n) : R := match r with | .leaf (.inr a) => a | _ => 0

def erase : {k : ℕ} → Program (Node (Bare m R)) k → Program (Node (Form m)) k
  | _,.empty => .empty
  | _,.push p g => (erase p).push ⟨g.op,eraseRef g.left,eraseRef g.right⟩

def constants : {k : ℕ} → Program (Node (Bare m R)) k → Fin k → Bool → R
  | _,.empty => Fin.elim0
  | _,.push p g => Fin.cases (fun b => if b then constant g.right else constant g.left) (constants p)

def shapeOf (p : Program (Node (Bare m R)) n) (out : Ref (Bare m R) n) : Shape m n := ⟨erase p,eraseRef out⟩

def paramsOf (p : Program (Node (Bare m R)) n) (out : Ref (Bare m R) n) : Slot n → R :=
  Sum.elim (fun z => constants p z.1 z.2) (fun _ => constant out)

private theorem erase_read (x : Fin m → S) (φ : R →+* S) (v : Fin n → S) (r : Ref (Bare m R) n) :
    (eraseRef r).value (Sum.elim x (fun _ => φ (constant r))) v=r.value (Sum.elim x φ) v := by
  rcases r with (i|a)|i <;> rfl

private theorem erased_registers (x : Fin m → S) (φ : R →+* S) {n : ℕ} (p : Program (Node (Bare m R)) n) :
    registers x (erase p) (fun i b => φ (constants p i b))=p.run (Node.value (Sum.elim x φ)) := by
  induction p with
  | empty => exact funext fun i => i.elim0
  | @push n p g ih =>
    funext i
    cases i using Fin.cases with
    | succ i => exact congrFun ih i
    | zero =>
      change g.op.value ((eraseRef g.left).value (Sum.elim x (fun _ => φ (constant g.left))) _)
        ((eraseRef g.right).value (Sum.elim x (fun _ => φ (constant g.right))) _)=_
      rw [erase_read,erase_read]
      simp only [constants,Fin.cases_succ]
      rw [ih]; rfl

/-- Every bare scalar/variable circuit, including an output consisting of a
single scalar, has this topology and at most 2n+1 parameter positions. -/
theorem freeze (p : Program (Node (Bare m R)) n) (out : Ref (Bare m R) n) (x : Fin m → S) (φ : R →+* S) :
    run (shapeOf p out) x (φ ∘ paramsOf p out)=out.value (Sum.elim x φ) (p.run (Node.value (Sum.elim x φ))) := by
  change (eraseRef out).value (Sum.elim x (fun _ => φ (constant out))) (registers x (erase p) (fun i b => φ (constants p i b)))=_
  rw [erase_read,erased_registers]

private def fillRef (r : Ref (Form m) n) (a : R) : Ref (Bare m R) n := match r with
  | .gate i => .gate i
  | .leaf (.inl i) => .leaf (.inl i)
  | .leaf (.inr _) => .leaf (.inr a)

def fill : {n : ℕ} → Program (Node (Form m)) n → (Fin n → Bool → R) → Program (Node (Bare m R)) n
  | _,.empty,_ => .empty
  | _,.push p g,t => (fill p (fun i => t i.succ)).push ⟨g.op,fillRef g.left (t 0 false),fillRef g.right (t 0 true)⟩

def instantiate (g : Shape m n) (t : Slot n → R) : Program (Node (Bare m R)) n × Ref (Bare m R) n :=
  (fill g.program (fun i b => t (.inl (i,b))),fillRef g.output (t (.inr ())))

private theorem fill_read (x : Fin m → S) (φ : R →+* S) (v : Fin n → S) (r : Ref (Form m) n) (a : R) :
    (fillRef r a).value (Sum.elim x φ) v=r.value (Sum.elim x (fun _ => φ a)) v := by
  rcases r with (i|u)|i <;> rfl

private theorem filled_registers (x : Fin m → S) (φ : R →+* S) {n : ℕ} (p : Program (Node (Form m)) n)
    (t : Fin n → Bool → R) : (fill p t).run (Node.value (Sum.elim x φ))=registers x p (fun i b => φ (t i b)) := by
  induction p with
  | empty => exact funext fun i => i.elim0
  | @push n p g ih =>
    funext i
    cases i using Fin.cases with
    | succ i => exact congrFun (ih _) i
    | zero =>
      change g.op.value ((fillRef g.left _).value (Sum.elim x φ) _) ((fillRef g.right _).value (Sum.elim x φ) _)=_
      rw [fill_read,fill_read,ih]; rfl

/-- Instantiation returns an actual ordinary shared DAG over the new field,
with exactly the same number of binary gates and an ordinary output wire. -/
theorem instantiate_run (g : Shape m n) (t : Slot n → R) (x : Fin m → S) (φ : R →+* S) :
    (instantiate g t).2.value (Sum.elim x φ) ((instantiate g t).1.run (Node.value (Sum.elim x φ)))=
      run g x (φ ∘ t) := by
  change (fillRef g.output _).value (Sum.elim x φ) ((fill g.program _).run _)=_
  rw [fill_read,filled_registers]; rfl

theorem slots (n : ℕ) : Fintype.card (Slot n)=2*n+1 := by simp [Slot,Nat.mul_comm]

#print axioms run_natural
#print axioms parameter_eval
#print axioms freeze
#print axioms instantiate_run
#print axioms slots

end Paper7.NativeTopology
