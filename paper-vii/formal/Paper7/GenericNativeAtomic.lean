import Paper7.GenericNativeBoolean

/-! Public bit decoders are inserted into one actual native DAG.
All decoders read the same single external atomic input port. Each
decoder's primitive gates occur once; no value-acquisition callback is
introduced when their truth-valued outputs feed the given Boolean DAG. -/
namespace Paper7.GenericNative
open SharedCircuit

def State.call {S : Signature} {I J : Type} {n : ℕ} (s : State S I (Fin n))
    (m : Macro S J) (args : J → Port I s.size) : State S I (Fin (n+1)) :=
  let seed : State S I (Port I s.size):=⟨s.size,s.body,id⟩
  let renamed:=m.rename args
  let p:=append seed renamed.body
  ⟨p.state.size,p.state.body,Fin.cases (p.ref renamed.result) (fun i => p.state.names (s.names i))⟩

theorem State.call_size {S : Signature} {I J : Type} {n : ℕ} (s : State S I (Fin n))
    (m : Macro S J) (args : J → Port I s.size) : (s.call m args).size=s.size+m.size := by
  exact append_size (⟨s.size,s.body,id⟩ : State S I (Port I s.size)) (m.rename args).body

theorem State.call_values {S : Signature} {I J : Type} {n : ℕ} (s : State S I (Fin n))
    (m : Macro S J) (args : J → Port I s.size) (x : I → S.Value) :
    (s.call m args).values x=Fin.cases
      (m.value (fun j => (args j).value x (s.body.run (Gate.value x)))) (s.values x) := by
  let seed : State S I (Port I s.size):=⟨s.size,s.body,id⟩
  let renamed:=m.rename args
  funext i
  refine Fin.cases ?_ (fun j => congrFun (append_values seed renamed.body x).1 (s.names j)) i
  have h:=Macro.insert_value renamed seed x
  rw [Macro.renamed_value] at h
  exact h

theorem State.call_legal {S : Signature} {I J : Type} {n : ℕ} (s : State S I (Fin n))
    (m : Macro S J) (args : J → Port I s.size) (x : I → S.Value)
    (initial : Legal x s.body)
    (valid : Legal (fun j => (args j).value x (s.body.run (Gate.value x))) m.body) :
    Legal x (s.call m args).body := by
  apply append_legal (⟨s.size,s.body,id⟩ : State S I (Port I s.size)) (m.rename args).body _ initial
  exact (rename_legal _ m.body _).2 valid

structure Decoder (S : Signature) (T : Truth S) (w : ℕ) where
  atom : (Fin w → Bool) → S.Value
  code : Fin w → Macro S Unit
  value : ∀x j,(code j).value (fun _ => atom x)=T.bit (x j)
  legal : ∀x j,Legal (fun _ => atom x) (code j).body

def decode {S : Signature} {T : Truth S} {w : ℕ} (D : Decoder S T w) :
    (n : ℕ) → (Fin n → Fin w) → State S Unit (Fin n)
  | 0,_ => ⟨0,.empty,Fin.elim0⟩
  | n+1,ids => (decode D n (fun j => ids j.succ)).call (D.code (ids 0)) (fun _ => .input ())

theorem decode_values {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (ids : Fin n → Fin w) (x : Fin w → Bool) :
    (decode D n ids).values (fun _ => D.atom x)=fun j => T.bit (x (ids j)) := by
  induction n with
  | zero => exact funext (fun i => i.elim0)
  | succ n ih =>
    change ((decode D n (fun j => ids j.succ)).call (D.code (ids 0)) _).values _=_
    rw [State.call_values]
    simp only [Port.value]
    rw [D.value,ih]
    funext i;exact Fin.cases rfl (fun _ => rfl) i

theorem decode_legal {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (ids : Fin n → Fin w) (x : Fin w → Bool) :
    Legal (fun _ => D.atom x) (decode D n ids).body := by
  induction n with
  | zero => trivial
  | succ n ih => exact State.call_legal _ _ _ _ (ih _) (D.legal x _)

theorem decode_size {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (ids : Fin n → Fin w) (K : ℕ) (bound : ∀j,(D.code j).size≤K) :
    (decode D n ids).size≤n*K := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change ((decode D n (fun j => ids j.succ)).call (D.code (ids 0)) _).size≤_
    rw [State.call_size]
    simpa [Nat.add_mul] using Nat.add_le_add (ih _) (bound _)

def atomicCompile {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) : Pack S Unit (Fin w) (T.compile p).size :=
  append (decode D w id) (T.compile p).body

def atomicOutputs {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) : Fin n → Port Unit (atomicCompile D p).state.size :=
  fun j => (atomicCompile D p).ref ((T.compile p).names j)

theorem atomic_value {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) (j : Fin n) :
    (atomicOutputs D p j).value (fun _ => D.atom x)
      ((atomicCompile D p).state.body.run (Gate.value (fun _ => D.atom x))) =
      T.bit (p.run (BoolGate.interpret x) j) := by
  rw [atomicOutputs,Pack.ref_value]
  unfold atomicCompile
  have h:=append_values (decode D w id) (T.compile p).body (fun _ => D.atom x)
  rw [h.1,funext h.2,decode_values]
  exact congrFun (T.compiled_values p x) j

theorem atomic_legal {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) :
    Legal (fun _ => D.atom x) (atomicCompile D p).state.body := by
  apply append_legal _ _ _ (decode_legal D id x)
  rw [decode_values]
  exact T.compiled_legal p x

theorem atomic_size {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) (K : ℕ) (bound : ∀j,(D.code j).size≤K) :
    (atomicCompile D p).state.size≤w*K+n*T.limit := by
  rw [atomicCompile,append_size]
  exact Nat.add_le_add (decode_size D id K bound) (T.compiled_size p)

/-- A given projection is a one-gate Boolean DAG. Any translation of
all given DAGs must therefore supply every composable decoder. Uniform
code-generation costs are kept in the physical compiler interface. -/
def projection (w : ℕ) (j : Fin w) : Program (BoolGate (Fin w)) 1 :=
  Program.empty.push (.input j)

theorem projection_value (w : ℕ) (j : Fin w) (x : Fin w → Bool) :
    (projection w j).run (BoolGate.interpret x) 0=x j := rfl

theorem decoder_necessary {S : Signature} (T : Truth S) (w : ℕ)
    (atom : (Fin w → Bool) → S.Value)
    (translate : {n : ℕ} → Program (BoolGate (Fin w)) n → Fin n → Macro S Unit)
    (correct : ∀{n} (p : Program (BoolGate (Fin w)) n) j x,
      (translate p j).value (fun _ => atom x)=T.bit (p.run (BoolGate.interpret x) j))
    (valid : ∀{n} (p : Program (BoolGate (Fin w)) n) j x,
      Legal (fun _ => atom x) (translate p j).body) :
    ∃D : Decoder S T w,D.atom=atom ∧ ∀j,D.code j=translate (projection w j) 0 := by
  refine ⟨⟨atom,fun j => translate (projection w j) 0,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro x j;exact correct (projection w j) 0 x
  · intro x j;exact valid (projection w j) 0 x

#print axioms atomic_value
#print axioms atomic_legal
#print axioms atomic_size
#print axioms decoder_necessary
end Paper7.GenericNative
