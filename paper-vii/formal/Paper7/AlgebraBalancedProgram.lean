import Paper7.AlgebraBalancedBorder

/-! Uncharged affine leaves, binary arithmetic gates, and pruning-free
normalization into an indexed register DAG. Every original binary gate
costs three registers including the two possible leaf occurrences. -/

namespace Paper7.BalancedFactors

open SharedCircuit MvPolynomial EuclideanCuts

inductive Ref (A : Type) (n : ℕ) where
  | leaf (a : A)
  | gate (i : Fin n)

inductive Binary where | add | sub | mul

structure Node (A : Type) (n : ℕ) where
  op : Binary
  left : Ref A n
  right : Ref A n

variable {A S G K : Type} [CommRing S] [CommRing K]

def Ref.value {n : ℕ} (leaf : A → S) (v : Fin n → S) : Ref A n → S
  | .leaf a => leaf a
  | .gate i => v i

def Binary.value (a b : S) : Binary → S
  | .add => a+b
  | .sub => a-b
  | .mul => a*b

def Node.value {n : ℕ} (leaf : A → S) (g : Node A n) (v : Fin n → S) :=
  g.op.value (g.left.value leaf v) (g.right.value leaf v)

structure Pack (A K : Type) (n : ℕ) where
  size : ℕ
  slp : SLP A K size
  keep : Fin n → Fin size

private def readNode [Zero K] {n m : ℕ} : Ref A n → ArithGate A K m
  | .leaf a => .input a
  | .gate _ => .constant 0

private def readRef {n m : ℕ} (ρ : Fin n → Fin m) : Ref A n → Fin (m+1)
  | .leaf _ => 0
  | .gate i => (ρ i).succ

private def binaryNode {n : ℕ} (op : Binary) (a b : Fin n) : ArithGate A K n :=
  match op with | .add => .add a b | .sub => .sub a b | .mul => .mul a b

private def step {n : ℕ} (P : Pack A K n) (g : Node A n) : Pack A K (n+1) :=
  let a := P.slp.push (readNode g.left)
  let b := a.push (readNode g.right)
  let i := (readRef P.keep g.left).succ
  let j := readRef (fun k => (P.keep k).succ) g.right
  ⟨P.size+3,b.push (binaryNode g.op i j),Fin.cases 0 (fun k => (P.keep k).succ.succ.succ)⟩

def compile : {n : ℕ} → Program (Node A) n → Pack A K n
  | _,.empty => ⟨0,.empty,Fin.elim0⟩
  | _,.push prev g => step (compile prev) g

theorem compile_size {n : ℕ} (p : Program (Node A) n) : (compile (K:=K) p).size=3*n := by
  induction p with
  | empty => rfl
  | push prev g ih => change (compile (K:=K) prev).size+3=_; omega

private theorem read_eq {n m : ℕ} (prog : SLP A K m) (x : A → Poly G K) (ρ : Fin n → Fin m)
    (w : Ref A n) : values (prog.push (readNode w)) x (readRef ρ w)=w.value x (values prog x ∘ ρ) := by
  cases w <;> rfl

/-- Source sharing survives normalization, and a free leaf can also be the final output. -/
theorem compile_value {n : ℕ} (p : Program (Node A) n) (x : A → Poly G K) (i : Fin n) :
    values (compile (K:=K) p).slp x ((compile (K:=K) p).keep i)=p.run (Node.value x) i := by
  induction p with
  | empty => exact Fin.elim0 i
  | @push n prev g ih =>
    cases i using Fin.cases with
    | succ k => exact ih k
    | zero =>
      let z := compile (K:=K) prev
      let a := z.slp.push (readNode g.left)
      let b := a.push (readNode g.right)
      let i := (readRef z.keep g.left).succ
      let j := readRef (fun k => (z.keep k).succ) g.right
      have old : values z.slp x ∘ z.keep=prev.run (Node.value x) := funext ih
      have left : values b x i=g.left.value x (prev.run (Node.value x)) := (read_eq z.slp x z.keep g.left).trans (congrArg (fun v => Ref.value x v g.left) old)
      have right : values b x j=g.right.value x (prev.run (Node.value x)) :=
        (read_eq a x (fun k => (z.keep k).succ) g.right).trans (congrArg (fun v => Ref.value x v g.right) old)
      change ArithGate.interpret x ((binaryNode g.op i j).mapConstants C) (values b x)=_
      change _=g.op.value _ _
      cases go : g.op <;> simp [binaryNode,ArithGate.mapConstants,ArithGate.interpret,Binary.value,left,right]

/-- The source size is the number of binary arithmetic operations. The source
allows arbitrary fanout, free affine leaves and an output specified by a wire. -/
def binaryOutputs (G K : Type) [Field K] (d s : ℕ) : Set (Exponents G d → K) :=
  {T | ∃ (n : ℕ) (_ : n≤s) (p : Program (Node (AffineLeaf G K)) n) (out : Ref (AffineLeaf G K) n),
    T=coefficients d (out.value Subtype.val (p.run (Node.value Subtype.val)))}

theorem binary_to_register {S : Type} [Field S] (G : Type) (d s : ℕ) :
    binaryOutputs G S d s ⊆ outputs G S d (3*s+1) := by
  rintro _ ⟨n,hn,p,out,rfl⟩
  let z := compile (K:=S) p
  let x := (Subtype.val : AffineLeaf G S → Poly G S)
  let prog := z.slp.push (readNode out)
  have h := compile_size (K:=S) p
  refine ⟨z.size+1,by dsimp only [z]; omega,prog,readRef z.keep out,?_⟩
  congr 1
  change out.value x (p.run (Node.value x))=values prog x (readRef z.keep out)
  exact ((read_eq z.slp x z.keep out).trans (congrArg (fun v => Ref.value x v out) (funext (compile_value p x)))).symm

/-- Zariski border is monotone under the concrete circuit conversion. -/
theorem binary_border {S : Type} [Field S] (G : Type) (d s : ℕ) (T : Exponents G d → S)
    (ht : Border (binaryOutputs G S d s) T) : Border (outputs G S d (3*s+1)) T :=
  fun f hf => ht f (fun t h => hf t (binary_to_register G d s h))

#print axioms compile_size
#print axioms compile_value
#print axioms binary_to_register
#print axioms binary_border

end Paper7.BalancedFactors
