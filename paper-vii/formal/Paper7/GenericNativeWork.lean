import Paper7.GenericNativeOriginal

/-! Actual primitive costs transport through the same shared compiler.
The tariff may charge all bits of operands and results, certificate
generation/checking, table access, addressing and local working space.
No unit-cost assumption on an arbitrary native primitive is used. -/
namespace Paper7.GenericNative.Work
open SharedCircuit

abbrev Price (S : Signature) := (o : S.Op) → (Fin (S.arity o) → S.Value) → ℕ

def work {S : Signature} {I : Type} (price : Price S) (x : I → S.Value) :
    {n : ℕ} → Program (Gate S I) n → ℕ
  | _,.empty=>0
  | _,.push p g=>work price x p+price g.op (fun j=>(g.args j).value x (p.run (Gate.value x)))

theorem renamed {S : Signature} {I J : Type} (price : Price S) {n : ℕ}
    (f : I → J) (p : Program (Gate S I) n) (x : J → S.Value) :
    work price x (rename f p)=work price (x ∘ f) p := by
  induction p with
  | empty=>rfl
  | push p g ih=>
    change work price x (rename f p)+price g.op (fun j=>((g.args j).rename f).value x _)=_
    simp_rw [ih,Port.rename_value,rename_values]
    rfl

theorem appended {S : Signature} {I J : Type} (price : Price S) {n : ℕ}
    (seed : State S I J) (p : Program (Gate S J) n) (x : I → S.Value) :
    work price x (append seed p).state.body=work price x seed.body+work price (seed.values x) p := by
  induction p with
  | empty=>simp [append,work]
  | push p g ih=>
    change work price x (append seed p).state.body+
      price g.op (fun j=>((append seed p).ref (g.args j)).value x _)=_
    simp_rw [Pack.ref_value,(append_values seed p x).1,funext (append_values seed p x).2]
    rw [ih]
    simp only [work,Nat.add_assoc]

theorem called {S : Signature} {I J : Type} (price : Price S) {n : ℕ}
    (s : State S I (Fin n)) (m : Macro S J) (args : J → Port I s.size) (x : I → S.Value) :
    work price x (s.call m args).body=work price x s.body+
      work price (fun j=>(args j).value x (s.body.run (Gate.value x))) m.body := by
  change work price x (append (⟨s.size,s.body,id⟩ : State S I (Port I s.size))
    (rename args m.body)).state.body=_
  rw [appended,renamed]
  rfl

def blockWork {S : Signature} {w : ℕ} (price : Price S) (x : Fin w → S.Value) :
    {n : ℕ} → Program (Blocks.Block S w) n → ℕ
  | _,.empty=>0
  | _,.push p b=>blockWork price x p+
    work price (fun j=>(b.args j).value x (p.run (Blocks.Block.value x))) b.native.body

theorem flattened {S : Signature} {w n : ℕ} (price : Price S)
    (p : Program (Blocks.Block S w) n) (x : Fin w → S.Value) :
    work price x (Blocks.flatten p).body=blockWork price x p := by
  induction p with
  | empty=>rfl
  | push p b ih=>
    change work price x ((Blocks.flatten p).call b.native _).body=_
    rw [called]
    simp_rw [Blocks.reference_value,Blocks.flatten_values,ih]
    rfl

def limit {S : Signature} (T : Truth S) (price : Price S) : ℕ :=
  work price Empty.elim (T.constant false).body+
  work price Empty.elim (T.constant true).body+
  work price (fun b=>T.bit (if b then false else false)) T.nand.body+
  work price (fun b=>T.bit (if b then true else false)) T.nand.body+
  work price (fun b=>T.bit (if b then false else true)) T.nand.body+
  work price (fun b=>T.bit (if b then true else true)) T.nand.body

theorem constant_bound {S : Signature} (T : Truth S) (price : Price S) (b : Bool) :
    work price Empty.elim (T.constant b).body≤limit T price := by
  unfold limit
  cases b <;>omega

theorem nand_bound {S : Signature} (T : Truth S) (price : Price S) (x y : Bool) :
    work price (fun b=>T.bit (if b then y else x)) T.nand.body≤limit T price := by
  unfold limit
  cases x <;>cases y <;>omega

theorem gate_bound {S : Signature} (T : Truth S) (price : Price S) {w n : ℕ}
    (g : BoolGate (Fin w) n) (x : Fin w → Bool) (old : Fin n → Bool) :
    work price (fun j=>((Blocks.fromGate T g).args j).value (T.bit ∘ x) (T.bit ∘ old))
      (Blocks.fromGate T g).native.body≤limit T price := by
  cases g with
  | input i=>exact Nat.zero_le _
  | constant b=>
    change work price (fun j : Empty=>((Blocks.fromGate T (BoolGate.constant b)).args j).value
      (T.bit ∘ x) (T.bit ∘ old)) (T.constant b).body≤limit T price
    have e : (fun j : Empty=>((Blocks.fromGate T (BoolGate.constant b)).args j).value
        (T.bit ∘ x) (T.bit ∘ old))=Empty.elim := funext (fun e=>e.elim)
    rw [e];exact constant_bound T price b
  | nand i j=>
    change work price (fun b : Bool=>((Blocks.fromGate T (BoolGate.nand i j)).args b).value
      (T.bit ∘ x) (T.bit ∘ old)) T.nand.body≤limit T price
    have e : (fun b : Bool=>((Blocks.fromGate T (BoolGate.nand i j)).args b).value
        (T.bit ∘ x) (T.bit ∘ old))=(fun b : Bool=>T.bit (if b then old j else old i)) := by
      funext b;cases b <;>rfl
    rw [e];exact nand_bound T price _ _

theorem original {S : Signature} (T : Truth S) (price : Price S) {w n : ℕ}
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) :
    work price (T.bit ∘ x) (Blocks.flatten (Blocks.translate T p)).body≤n*limit T price := by
  rw [flattened]
  induction p with
  | empty=>exact Nat.zero_le _
  | push p g ih=>
    change blockWork price (T.bit ∘ x) (Blocks.translate T p)+work price
      (fun j=>((Blocks.fromGate T g).args j).value (T.bit ∘ x)
        ((Blocks.translate T p).run (Blocks.Block.value (T.bit ∘ x)))) (Blocks.fromGate T g).native.body≤_
    rw [Blocks.values]
    simpa [Nat.add_mul] using Nat.add_le_add ih (gate_bound T price g x _)

#print axioms appended
#print axioms flattened
#print axioms original
end Paper7.GenericNative.Work
