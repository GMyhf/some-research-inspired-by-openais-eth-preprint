import Paper7.HamiltonianArithmeticResidual
import Paper7.AlgebraBalancedProgram

/-! Flatten the nonuniform arithmetic circuit used by VP/VNP. Every source
binary gate contributes one shared register; all free leaves here are
single input variables or field scalars, including unbounded fanout. -/
noncomputable section
namespace Paper7.HamiltonianRegisters
open TreeDescent SharedCircuit BalancedFactors MvPolynomial
open scoped BigOperators Classical
variable {K G I J O:Type} [Field K]

abbrev Leaf (K G:Type):=Wire K G
abbrev Prog (K G:Type) (n:ℕ):=Program (Node (Leaf K G)) n
abbrev Read (K G:Type) (n:ℕ):=Ref (Leaf K G) n

def meaning {n:ℕ} (p:Prog K G n) (w:Read K G n):MvPolynomial G K:=
  w.value (Wire.evalMap C X) (p.run (Node.value (Wire.evalMap C X)))

def Known (x:I→MvPolynomial G K) (c:ℕ):Prop:=∃n:ℕ,n≤c ∧ ∃p:Prog K G n,
  ∀i,∃w:Read K G n,meaning p w=x i

def selects {x:I→MvPolynomial G K} {y:O→MvPolynomial G K} (h:∀o,∃i,x i=y o) {c:ℕ} (input:Known x c):Known y c:=by
  obtain ⟨n,hn,p,available⟩:=input
  exact ⟨n,hn,p,fun o=>by obtain ⟨i,eq⟩:=h o;rw [←eq];exact available i⟩

def Extends (x:I→MvPolynomial G K) (y:O→MvPolynomial G K) (c:ℕ):Prop:=
  ∀(D:Type) (d:D→MvPolynomial G K) (n:ℕ), Known (Sum.elim d x) n→Known (Sum.elim d y) (n+c)

theorem joined {x:I→MvPolynomial G K} {y:J→MvPolynomial G K} {z:O→MvPolynomial G K} {a b:ℕ}
    (h:Extends x y a) (k:Extends x z b):Extends x (Sum.elim y z) (a+b):=by
  intro D d n input
  have src:Known (Sum.elim (Sum.elim d x) x) n:=selects (fun t=>by
    rcases t with t|i;exact ⟨t,rfl⟩;exact ⟨.inr i,rfl⟩) input
  have one:=h _ _ _ src
  have two:Known (Sum.elim (Sum.elim d y) x) (n+a):=selects (fun t=>by
    rcases t with (q|j)|i;exact ⟨.inl (.inl q),rfl⟩;exact ⟨.inr j,rfl⟩;exact ⟨.inl (.inr i),rfl⟩) one
  have all_:=k _ _ _ two;rw [←Nat.add_assoc]
  exact selects (fun t=>by
    rcases t with q|(j|o);exact ⟨.inl (.inl q),rfl⟩;exact ⟨.inl (.inr j),rfl⟩;exact ⟨.inr o,rfl⟩) all_

theorem freemap (x:I→MvPolynomial G K) (w:O→Wire K I):Extends x (fun o=>Wire.evalMap C x (w o)) 0:=by
  intro D d n input;rw [Nat.add_zero]
  obtain ⟨m,hm,p,old⟩:=input
  refine ⟨m,hm,p,?_⟩;rintro (i|o)
  · exact old (.inl i)
  · cases h:w o with
    | inl i=>simpa only [Sum.elim_inr,h,Wire.evalMap,Sum.elim_inl] using old (.inr i)
    | inr r=>exact ⟨.leaf (.inr r),by simp [meaning,Ref.value,h,Wire.evalMap]⟩

def lift {n:ℕ}:Read K G n→Read K G (n+1)
  | .leaf a=>.leaf a
  | .gate i=>.gate i.succ
theorem lift_correct {n:ℕ} (p:Prog K G n) (g:Node (Leaf K G) n) (r:Read K G n):
    meaning (p.push g) (lift r)=meaning p r:=by cases r <;>rfl

theorem binary (x:I→MvPolynomial G K) (op:Op) (a b:Wire K I):
    Extends x (fun _:Unit=>op.eval (Wire.evalMap C x a) (Wire.evalMap C x b)) 1:=by
  intro D d n input;obtain ⟨m,hm,p,old⟩:=input
  have read_ (u:Wire K I):∃w:Read K G m,meaning p w=Wire.evalMap C x u:=by
    cases u with
    | inl i=>exact old (.inr i)
    | inr r=>exact ⟨.leaf (.inr r),rfl⟩
  obtain ⟨l,hl⟩:=read_ a;obtain ⟨r,hr⟩:=read_ b
  let op_:Binary:=match op with
    | .add=>.add
    | .mul=>.mul
  let q:Node (Leaf K G) m:=⟨op_,l,r⟩
  refine ⟨m+1,by omega,p.push q,?_⟩;rintro (j|_)
  · obtain ⟨w,ok⟩:=old (.inl j);exact ⟨lift w,(lift_correct p q w).trans ok⟩
  · refine ⟨.gate 0,?_⟩;cases op <;>simp only [Sum.elim_inr,Op.eval] <;>
      (rw [←hl,←hr];rfl)

theorem bundle (x:I→MvPolynomial G K) (m:ℕ) (y:Fin m→MvPolynomial G K) (fees:Fin m→ℕ)
    (run_:∀i,Extends x (fun _:Unit=>y i) (fees i)):Extends x y (∑i,fees i):=by
  induction m with
  | zero=>
    intro D d n old;simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
    exact selects (fun t=>by
      cases t with
      | inl a=>exact ⟨.inl a,rfl⟩
      | inr e=>exact e.elim0) old
  | succ m ih=>
    have a:=joined (run_ 0) (ih (fun i=>y i.succ) (fun i=>fees i.succ) (fun i=>run_ i.succ))
    rw [Fin.sum_univ_succ];intro D d n old
    exact selects (fun t=>by
      rcases t with e|i
      · exact ⟨.inl e,rfl⟩
      · refine Fin.cases ⟨.inr (.inl ()),rfl⟩ (fun j=>⟨.inr (.inr j),rfl⟩) i) (a D d n old)

theorem flatten (c:Circuit K I O) (x:I→MvPolynomial G K):Extends x (c.evalMap C x) c.gates:=by
  induction c with
  | wiring w=>exact freemap x w
  | gate op a b=>exact binary x op a b
  | seq p q hp hq=>intro D d n old;simpa only [Circuit.gates,Nat.add_assoc] using hq (p.evalMap C x) D d (n+p.gates) (hp x D d n old)
  | par p q hp hq=>exact joined (hp x) (hq x)
  | @bundle I m ps ih=>exact bundle x m _ _ (fun i=>ih i x)

theorem registers (c:Circuit K G Unit):∃n:ℕ,n≤c.gates ∧ ∃p:Prog K G n,∃r:Read K G n,
    meaning p r=c.evalMap C X ():=by
  let z:Empty→MvPolynomial G K:=Empty.elim
  have empty_:Known (Sum.elim z (X (R:=K))) 0:=by
    refine ⟨0,le_rfl,.empty,?_⟩;rintro (e|i);exact e.elim;exact ⟨.leaf (.inl i),rfl⟩
  obtain ⟨n,hn,p,h⟩:=flatten c X Empty z 0 empty_
  exact ⟨n,by simpa using hn,p,h (.inr ())⟩

end Paper7.HamiltonianRegisters
#print axioms Paper7.HamiltonianRegisters.registers
