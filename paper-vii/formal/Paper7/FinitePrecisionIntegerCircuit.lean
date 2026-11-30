import Paper7.FinitePrecisionBinaryPanel
import Paper7.AlgebraTreeCircuit

/-! A shared integer arithmetic graph on any finite array of words can
be evaluated modulo a power of two. The two constant rails are generated
once for the entire graph, including arbitrary fan-out and unused ports. -/

namespace Paper7.IntegerCircuit

open TreeDescent WordSimulation BinaryPanel
open scoped BigOperators

variable {I O:Type} {B:ℕ}

abbrev Rails (I:Type) (B:ℕ) := (I×Fin B)⊕Bool

def port (B:ℕ) (w:TreeDescent.Wire ℤ I) (j:Fin B) : Rails I B :=
  w.elim (fun i=>.inl (i,j)) (fun v=>.inr (enc B v j))

def words (B:ℕ) (x:I→ℤ) : I×Fin B→Bool := fun p=>enc B (x p.1) p.2
def feed (B:ℕ) (x:I→ℤ) : Rails I B→Bool := Sum.elim (words B x) id

theorem port_value (x:I→ℤ) (w:TreeDescent.Wire ℤ I) : feed B x ∘ port B w=enc B (w.eval x) := by
  cases w <;> rfl

def opcode : Op→RingOp | .add=>.add | .mul=>.mul

theorem op_value (o:Op) (x y:ℤ) : arithmetic (opcode o) x y=o.eval x y := by cases o <;> rfl

def combinePort {P Q:Type} : ((P⊕Q)×Fin B)→((P×Fin B)⊕(Q×Fin B))
  | (.inl p,j)=>.inl (p,j)
  | (.inr q,j)=>.inr (q,j)

def lower (B:ℕ) : {I O:Type}→Circuit ℤ I O→Block (Rails I B) (O×Fin B)
  | _,_,.wiring f=>.wire (fun o=>port B (f o.1) o.2)
  | _,_,.gate k l r=>((opcode k).block (port B l) (port B r)).project Prod.snd
  | _,_,.seq p q=>.seq (.fork (lower B p) (.wire Sum.inr)) (lower B q)
  | _,_,.par p q=>(Block.fork (lower B p) (lower B q)).project combinePort
  | _,_,.bundle (m:=m) f=>collect m (fun i=>(lower B (f i)).project (fun j=>((),j)))

theorem lower_run (c:Circuit ℤ I O) (x:I→ℤ) :
    (lower B c).run (feed B x)=words B (c.run x) := by
  induction c with
  | wiring f=>funext o;exact congrFun (port_value x (f o.1)) o.2
  | gate k l r=>
    funext o
    change ((opcode k).block (port B l) (port B r)).run (feed B x) o.2=_
    rw [RingOp.block_correct]
    rw [port_value,port_value,enc,enc,bitWord_bits,bitWord_bits,modular,op_value];rfl
  | seq p q hp hq=>
    change (lower B q).run (Sum.elim ((lower B p).run _) (_ ∘ Sum.inr))=_
    rw [hp]
    exact hq (p.run x)
  | par p q hp hq=>
    funext o
    rcases o with ⟨a|b,j⟩
    · exact congrFun (hp x) (a,j)
    · exact congrFun (hq x) (b,j)
  | bundle f ih=>
    funext ⟨i,j⟩
    rw [lower,collect_run,Block.run_project]
    exact congrFun (ih i x) ((),j)

theorem lower_cost (c:Circuit ℤ I O) : (lower B c).gates≤c.gates*gateBudget B := by
  induction c with
  | wiring f=>simp [lower,Block.gates,Circuit.gates]
  | gate k a b=>simpa [lower,Circuit.gates] using word_cost (opcode k) (port B a) (port B b)
  | seq p q hp hq=>simpa [lower,Circuit.gates,Block.gates,Nat.add_mul] using Nat.add_le_add hp hq
  | par p q hp hq=>simpa [lower,Circuit.gates,Block.gates,Nat.add_mul] using Nat.add_le_add hp hq
  | bundle f ih=>
    rw [lower,collect_cost,Circuit.gates,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _=>by simpa using ih i)

def rails : Block I Bool :=
  (Block.fork (.constant false) (.constant true)).project (fun b=>if b then .inr () else .inl ())

theorem rail_value (x:I→Bool) : rails.run x=id := by funext b;cases b <;> rfl

def compile (B:ℕ) (c:Circuit ℤ I O) : Block (I×Fin B) (O×Fin B) :=
  .seq (.fork (.wire id) rails) (lower B c)

theorem run (c:Circuit ℤ I O) (x:I→ℤ) : (compile B c).run (words B x)=words B (c.run x) := by
  change (lower B c).run (Sum.elim _ (rails.run (words B x)))=_
  rw [rail_value];exact lower_run c x

theorem cost (c:Circuit ℤ I O) : (compile B c).gates≤2+c.gates*gateBudget B := by
  change 2+(lower B c).gates≤_;exact Nat.add_le_add_left (lower_cost c) 2

theorem signed (c:Circuit ℤ I O) (x:I→ℤ) (o:O) (b:ℕ) (h:|c.run x o|≤(2:ℤ)^b) :
    (bitWord (fun j=>(compile (b+2) c).run (words (b+2) x) (o,j))).toInt=c.run x o := by
  simp only [run,words,enc,bitWord_bits]
  have bound:=abs_le.mp h
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals
    rw [show b+2-1=b+1 by omega,pow_succ]
    have pos:0<(2:ℤ)^b:=by positivity
    omega

#print axioms run
#print axioms cost
#print axioms signed

end Paper7.IntegerCircuit
