import Paper7.GraphExactThreeAffine

/-! The register state carries the ordinary input variables and all prior binary
results. Materialization therefore preserves sharing and polynomial identity. -/
namespace Paper7.GraphExactThree
open BalancedFactors TreeDescent MvPolynomial SharedCircuit HomogeneousCompilation
variable {K : Type} [Field K] {g n d : ℕ}
abbrev A (g:ℕ) (K:Type) [Field K]:=AffineLeaf (Fin g) K
abbrev State (g n:ℕ):=Fin g⊕Fin n

noncomputable def read : Ref (A g K) n→Expr K (State g n)
  | .leaf a=>affineExpr a
  | .gate i=>.atom (.inl (.inr i))

theorem read_value (a:Ref (A g K) n) (v:Fin n→MvPolynomial (Fin g) K):
    (read a).evalMap C (Sum.elim X v)=a.value Subtype.val v:=by
  cases a with
  | leaf a=>exact affine_value a v
  | gate i=>rfl

theorem read_cost (a:Ref (A g K) n):(read a).ops≤2*g+1:=by
  cases a with
  | leaf a=>exact (affine_cost _).le
  | gate i=>exact Nat.zero_le _

noncomputable def node (z:Node (A g K) n):Expr K (State g n):=
  match z.op with
  | .add=>.binary .add (read z.left) (read z.right)
  | .mul=>.binary .mul (read z.left) (read z.right)
  | .sub=>.binary .add (read z.left) (.binary .mul (.atom (.inr (-1))) (read z.right))

theorem node_value (z:Node (A g K) n) (v:Fin n→MvPolynomial (Fin g) K):
    (node z).evalMap C (Sum.elim X v)=z.value Subtype.val v:=by
  cases h:z.op <;> simp [node,Node.value,h,Expr.evalMap,Op.eval,read_value,Wire.evalMap,Binary.value,sub_eq_add_neg]

theorem node_cost (z:Node (A g K) n):(node z).ops≤4*g+4:=by
  have a:=read_cost z.left;have b:=read_cost z.right
  cases h:z.op <;> simp only [node,h,Expr.ops] <;> omega

def rewire : State g (n+1)→Wire K (State g n⊕Unit) :=
  Sum.elim (fun i=>.inl (.inl (.inl i))) (Fin.cases (.inl (.inr ())) (fun i=>.inl (.inl (.inr i))))

noncomputable def materialize : {n:ℕ}→Program (Node (A g K)) n→Circuit K (Fin g) (State g n)
  | _,.empty=>.wiring (Sum.elim Sum.inl Fin.elim0)
  | _,.push p z=>.seq (materialize p)
      (.seq (.par (.wiring Sum.inl) (node z).compile) (.wiring rewire))

theorem materialize_value (p:Program (Node (A g K)) n):
    (materialize p).evalMap C X=Sum.elim X (p.run (Node.value Subtype.val)):=by
  induction p with
  | empty=>funext i;rcases i with x|e;rfl;exact e.elim0
  | push p z ih=>
    funext i;rcases i with x|i
    · change (materialize p).evalMap C X (.inl x)=_
      rw [ih];rfl
    · cases i using Fin.cases with
      | zero=>
        change (node z).compile.evalMap C ((materialize p).evalMap C X) ()=_
        rw [ih,expr_compile,node_value];rfl
      | succ j=>
        change (materialize p).evalMap C X (.inr j)=_
        rw [ih];rfl

theorem materialize_cost (p:Program (Node (A g K)) n):
    (materialize p).gates≤(4*g+4)*n:=by
  induction p with
  | empty=>simp [materialize,Circuit.gates]
  | push p z ih=>
    simp only [materialize,Circuit.gates,Expr.compile_ops,Nat.zero_add,Nat.add_zero,Nat.mul_succ]
    exact Nat.add_le_add ih (node_cost z)

noncomputable def output (p:Program (Node (A g K)) n) (out:Ref (A g K) n):Circuit K (Fin g) Unit:=
  .seq (materialize p) (read out).compile
theorem output_value (p:Program (Node (A g K)) n) (out:Ref (A g K) n):
    (output p out).evalMap C X ()=out.value Subtype.val (p.run (Node.value Subtype.val)):=by
  simp only [output,Circuit.evalMap,materialize_value,expr_compile,read_value]
theorem output_cost (p:Program (Node (A g K)) n) (out:Ref (A g K) n):
    (output p out).gates≤(4*g+4)*n+(2*g+1):=by
  change (materialize p).gates+(read out).compile.gates≤_
  rw [Expr.compile_ops];exact Nat.add_le_add (materialize_cost p) (read_cost out)

def plainOutputs (g:ℕ) (K:Type) [Field K] (d b:ℕ):Set (Exponents (Fin g) d→K):=
  {T|∃(j:ℕ) (_:j≤b) (p:HamiltonianRegisters.Prog K (Fin g) j) (r:HamiltonianRegisters.Read K (Fin g) j),
    T=coefficients d (HamiltonianRegisters.meaning p r)}

theorem ordinary (s:ℕ):binaryOutputs (Fin g) K d s⊆plainOutputs g K d ((4*g+4)*s+(2*g+1)):=by
  rintro _ ⟨n,hn,p,r,rfl⟩
  obtain ⟨m,hm,q,w,eq⟩:=HamiltonianRegisters.registers (output p r)
  exact ⟨m,hm.trans ((output_cost p r).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)),q,w,
    congrArg (coefficients d) ((output_value p r).symm.trans eq.symm)⟩

theorem ordinary_border (s:ℕ) (T:Exponents (Fin g) d→K) (h:EuclideanCuts.Border (binaryOutputs (Fin g) K d s) T):
    EuclideanCuts.Border (plainOutputs g K d ((4*g+4)*s+(2*g+1))) T:=
  fun f hf=>h f (fun t ht=>hf t (ordinary s ht))
end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.output_value
#print axioms Paper7.GraphExactThree.ordinary_border
