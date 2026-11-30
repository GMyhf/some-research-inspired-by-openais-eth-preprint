import Paper7.GenericNativeMacro

/-! The reverse U3 simulation for arbitrary native primitive operations.
Only the supplied constant and NAND macros depend on the primitive
family. Compilation preserves the original Boolean DAG's sharing and
does not run that DAG on the private input. -/
namespace Paper7.GenericNative
open SharedCircuit

def Port.rename {I J : Type} {n : ℕ} (f : I → J) : Port I n → Port J n
  | .input i => .input (f i)
  | .gate i => .gate i

@[simp] theorem Port.rename_value {I J V : Type} {n : ℕ} (f : I → J)
    (x : J → V) (old : Fin n → V) (r : Port I n) :
    (r.rename f).value x old=r.value (x ∘ f) old := by
  cases r <;> rfl

def rename {S : Signature} {I J : Type} (f : I → J) :
    {n : ℕ} → Program (Gate S I) n → Program (Gate S J) n
  | _,.empty => .empty
  | _,.push p g => (rename f p).push ⟨g.op,fun j => (g.args j).rename f⟩

theorem rename_values {S : Signature} {I J : Type} {n : ℕ} (f : I → J)
    (p : Program (Gate S I) n) (x : J → S.Value) :
    (rename f p).run (Gate.value x)=p.run (Gate.value (x ∘ f)) := by
  induction p with
  | empty => rfl
  | push p g ih =>
    funext i
    refine Fin.cases ?_ (fun j => congrFun ih j) i
    change S.eval g.op (fun j => ((g.args j).rename f).value x _)=_
    simp_rw [Port.rename_value,ih]
    rfl

theorem rename_legal {S : Signature} {I J : Type} {n : ℕ} (f : I → J)
    (p : Program (Gate S I) n) (x : J → S.Value) :
    Legal x (rename f p) ↔ Legal (x ∘ f) p := by
  induction p with
  | empty => rfl
  | push p g ih =>
    change (Legal x (rename f p) ∧ S.legal g.op (fun j => ((g.args j).rename f).value x _)) ↔ _
    simp_rw [ih,Port.rename_value,rename_values]
    rfl

def Macro.rename {S : Signature} {I J : Type} (m : Macro S I) (f : I → J) : Macro S J :=
  ⟨m.size,GenericNative.rename f m.body,m.result.rename f⟩

theorem Macro.renamed_value {S : Signature} {I J : Type} (m : Macro S I) (f : I → J)
    (x : J → S.Value) : (m.rename f).value x=m.value (x ∘ f) := by
  unfold Macro.value Macro.rename
  rw [Port.rename_value,rename_values]

def State.extend {S : Signature} {I : Type} {n : ℕ} (s : State S I (Fin n))
    (m : Macro S (Fin n)) : State S I (Fin (n+1)) :=
  let p:=append s m.body
  ⟨p.state.size,p.state.body,Fin.cases (p.ref m.result) p.state.names⟩

theorem State.extend_size {S : Signature} {I : Type} {n : ℕ} (s : State S I (Fin n))
    (m : Macro S (Fin n)) : (s.extend m).size=s.size+m.size := by
  exact append_size s m.body

theorem State.extend_values {S : Signature} {I : Type} {n : ℕ} (s : State S I (Fin n))
    (m : Macro S (Fin n)) (x : I → S.Value) :
    (s.extend m).values x=Fin.cases (m.value (s.values x)) (s.values x) := by
  funext i
  refine Fin.cases ?_ (fun j => congrFun (append_values s m.body x).1 j) i
  exact Macro.insert_value m s x

def State.input {S : Signature} {I : Type} {n : ℕ} (s : State S I (Fin n)) (i : I) :
    State S I (Fin (n+1)) := ⟨s.size,s.body,Fin.cases (.input i) s.names⟩

structure Truth (S : Signature) where
  bit : Bool → S.Value
  separated : Function.Injective bit
  constant : Bool → Macro S Empty
  nand : Macro S Bool
  constant_value : ∀b,(constant b).value (Empty.elim)=bit b
  constant_legal : ∀b,Legal Empty.elim (constant b).body
  nand_value : ∀a b,nand.value (fun j => bit (if j then b else a))=bit (!(a && b))
  nand_legal : ∀a b,Legal (fun j => bit (if j then b else a)) nand.body

def Truth.limit {S : Signature} (T : Truth S) : ℕ :=
  max (max (T.constant false).size (T.constant true).size) T.nand.size

theorem Truth.constant_size {S : Signature} (T : Truth S) (b : Bool) :
    (T.constant b).size≤T.limit := by
  cases b
  · exact (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  · exact (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)

def Truth.step {S : Signature} {I : Type} {n : ℕ} (T : Truth S) (s : State S I (Fin n)) :
    BoolGate I n → State S I (Fin (n+1))
  | .input i => s.input i
  | .constant b => s.extend ((T.constant b).rename Empty.elim)
  | .nand i j => s.extend (T.nand.rename (fun b : Bool => if b then j else i))

def Truth.compile {S : Signature} {I : Type} (T : Truth S) :
    {n : ℕ} → Program (BoolGate I) n → State S I (Fin n)
  | _,.empty => ⟨0,.empty,Fin.elim0⟩
  | _,.push p g => T.step (T.compile p) g

theorem Truth.step_size {S : Signature} {I : Type} {n : ℕ} (T : Truth S)
    (s : State S I (Fin n)) (g : BoolGate I n) : (T.step s g).size≤s.size+T.limit := by
  cases g with
  | input i => exact Nat.le_add_right _ _
  | constant b => exact (State.extend_size _ _).le.trans (Nat.add_le_add_left (T.constant_size b) _)
  | nand i j => exact (State.extend_size _ _).le.trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)

theorem Truth.compiled_size {S : Signature} {I : Type} {n : ℕ} (T : Truth S)
    (p : Program (BoolGate I) n) : (T.compile p).size≤n*T.limit := by
  induction p with
  | empty => exact Nat.zero_le _
  | push p g ih =>
    exact (T.step_size _ g).trans (by simpa [Nat.add_mul] using Nat.add_le_add_right ih T.limit)

theorem Truth.step_values {S : Signature} {I : Type} {n : ℕ} (T : Truth S)
    (s : State S I (Fin n)) (g : BoolGate I n) (x : I → Bool) (old : Fin n → Bool)
    (values : s.values (T.bit ∘ x)=T.bit ∘ old) :
    (T.step s g).values (T.bit ∘ x)=T.bit ∘ Fin.cases (g.interpret x old) old := by
  cases g with
  | input i =>
    funext j
    refine Fin.cases rfl (fun k => congrFun values k) j
  | constant b =>
    rw [Truth.step,State.extend_values,Macro.renamed_value]
    have no_input : s.values (T.bit ∘ x) ∘ Empty.elim=Empty.elim := funext (fun e => e.elim)
    rw [no_input,T.constant_value,values]
    funext j; exact Fin.cases rfl (fun _ => rfl) j
  | nand i j =>
    rw [Truth.step,State.extend_values,Macro.renamed_value,values]
    have args : (T.bit ∘ old) ∘ (fun b : Bool => if b then j else i)=
        fun b : Bool => T.bit (if b then old j else old i) := by funext b;cases b <;> rfl
    rw [args,T.nand_value]
    funext k;exact Fin.cases rfl (fun _ => rfl) k

theorem Truth.compiled_values {S : Signature} {I : Type} {n : ℕ} (T : Truth S)
    (p : Program (BoolGate I) n) (x : I → Bool) :
    (T.compile p).values (T.bit ∘ x)=T.bit ∘ p.run (BoolGate.interpret x) := by
  induction p with
  | empty => exact funext (fun i => i.elim0)
  | push p g ih => exact T.step_values _ g x _ ih

theorem Truth.step_legal {S : Signature} {I : Type} {n : ℕ} (T : Truth S)
    (s : State S I (Fin n)) (g : BoolGate I n) (x : I → Bool) (old : Fin n → Bool)
    (values : s.values (T.bit ∘ x)=T.bit ∘ old) (valid : Legal (T.bit ∘ x) s.body) :
    Legal (T.bit ∘ x) (T.step s g).body := by
  cases g with
  | input i => exact valid
  | constant b =>
    apply append_legal s ((T.constant b).rename Empty.elim).body _ valid
    apply (rename_legal Empty.elim (T.constant b).body (s.values (T.bit ∘ x))).2
    have e : s.values (T.bit ∘ x) ∘ Empty.elim=Empty.elim := funext (fun e => e.elim)
    rw [e];exact T.constant_legal b
  | nand i j =>
    apply append_legal s (T.nand.rename (fun b : Bool => if b then j else i)).body _ valid
    apply (rename_legal _ T.nand.body _).2
    rw [values]
    have e : (T.bit ∘ old) ∘ (fun b : Bool => if b then j else i)=
        fun b : Bool => T.bit (if b then old j else old i) := by funext b;cases b <;> rfl
    rw [e];exact T.nand_legal _ _

theorem Truth.compiled_legal {S : Signature} {I : Type} {n : ℕ} (T : Truth S)
    (p : Program (BoolGate I) n) (x : I → Bool) : Legal (T.bit ∘ x) (T.compile p).body := by
  induction p with
  | empty => trivial
  | push p g ih => exact T.step_legal _ g x _ (T.compiled_values p x) ih

theorem Truth.original {S : Signature} {I : Type} {n : ℕ} (T : Truth S)
    (p : Program (BoolGate I) n) :
    (T.compile p).size≤n*T.limit ∧
    ∀x,Legal (T.bit ∘ x) (T.compile p).body ∧
      (T.compile p).values (T.bit ∘ x)=T.bit ∘ p.run (BoolGate.interpret x) :=
  ⟨T.compiled_size p,fun x => ⟨T.compiled_legal p x,T.compiled_values p x⟩⟩

#print axioms Truth.original
end Paper7.GenericNative
