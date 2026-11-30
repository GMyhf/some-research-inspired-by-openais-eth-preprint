import Paper7.QuantumGateLiteralWords
import Paper7.QuantumGateRegister

/-! The code tables are compiled once from the twelve specified fixed
gates. A parsed opcode selects the signed cyclotomic numerator table,
with the two output bits preceding the two input bits for a controlled gate. -/
namespace Paper7.QuantumGateLiterals
open QuantumGates QuantumCyclotomic QuantumSegments QuantumPolynomial QuantumMatrixProgram
open QuantumCircuit QuantumGateBytes QuantumCircuitFile NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def digit (j b:ℕ):Bool:=j.testBit b
def numbers₁ (g:Single) (j:ℕ):ℤ:=coords (single g (yAt j) (xAt j)) (cAt j)
def numbers₂ (g:Double) (j:ℕ):ℤ:=coords (pair g (digit j 5,digit j 4) (digit j 3,digit j 2)) (cAt j)
def oneIndex (g:Single):=singleTag g
def twoIndex (g:Double):=doubleTag g
def catalog (w d:Term k):List (ℕ×Family k):=
  ([Single.H,.T,.Tdg,.S,.Sdg,.X,.Z].map (fun g=>(oneIndex g,generate (numbers₁ g) w d 16)))++
  ([Double.CNOT,.CZ,.CS,.SWAP,.CH].map (fun g=>(twoIndex g,generate (numbers₂ g) w d 64)))
def select_ (tag:Term k):List (ℕ×Family k)→Family k
  | []=>.empty
  | (a,f)::fs=>.branch tag (.constant a) f (select_ tag fs)
theorem switch (tag:Term k) (v:Fin k→ℕ) (xs:List (ℕ×Family k)) :
    (select_ tag xs).rows v=((xs.lookup (tag.eval v)).getD .empty).rows v:=by
  induction xs with
  | nil=>rfl
  | cons t xs ih=>
    obtain ⟨a,f⟩:=t;change (if tag.eval v=a then f.rows v else _)=_
    by_cases eq:tag.eval v=a
    · subst a;simp [List.lookup]
    · simp [List.lookup,eq,beq_eq_false_iff_ne.mpr eq,ih]
def pairPos (a b c d:Bool) (i:Fin 4):=32*a.toNat+16*b.toNat+8*c.toNat+4*d.toNat+i.val
theorem look₁ (g:Single) (w d:Term k):(catalog w d).lookup (singleTag g)=some (generate (numbers₁ g) w d 16):=by cases g <;>rfl
theorem look₂ (g:Double) (w d:Term k):(catalog w d).lookup (doubleTag g)=some (generate (numbers₂ g) w d 64):=by cases g <;>rfl
theorem literal₁ (op w D:Term k) (g:Single) (v:Fin k→ℕ) (m:ℤ→Bool) (sel:op.eval v=singleTag g):
    let out:=rows 0 m ((select_ op (catalog w D)).rows v)
    agree (D.eval v) out m ∧ ∀y x i,view out ((off (D.plus w) w (position y x i)).eval v) (w.eval v)=
      encode (w.eval v) (coords (single g y x) i:FinitePrecision.Word (w.eval v)):=by
  rw [switch,sel,look₁];obtain ⟨keep,load⟩:=generated (numbers₁ g) w D v m 16;refine ⟨keep,?_⟩;intro y x i
  have addr:yAt (position y x i)=y ∧ xAt (position y x i)=x ∧ cAt (position y x i)=i ∧ position y x i<16:=by
    cases y <;>cases x <;>fin_cases i <;>decide
  simpa only [numbers₁,addr.1,addr.2.1,addr.2.2.1] using load _ addr.2.2.2
theorem literal₂ (op w D:Term k) (g:Double) (v:Fin k→ℕ) (m:ℤ→Bool) (sel:op.eval v=doubleTag g):
    let out:=rows 0 m ((select_ op (catalog w D)).rows v)
    agree (D.eval v) out m ∧ ∀a b c d i,view out ((off (D.plus w) w (pairPos a b c d i)).eval v) (w.eval v)=
      encode (w.eval v) (coords (pair g (a,b) (c,d)) i:FinitePrecision.Word (w.eval v)):=by
  rw [switch,sel,look₂];obtain ⟨keep,load⟩:=generated (numbers₂ g) w D v m 64;refine ⟨keep,?_⟩;intro a b c d i
  have dec_:digit (pairPos a b c d i) 5=a ∧ digit (pairPos a b c d i) 4=b ∧ digit (pairPos a b c d i) 3=c ∧ digit (pairPos a b c d i) 2=d ∧ cAt (pairPos a b c d i)=i ∧ pairPos a b c d i<64:=by
    cases a <;>cases b <;>cases c <;>cases d <;>fin_cases i <;>decide
  simpa only [numbers₂,dec_.1,dec_.2.1,dec_.2.2.1,dec_.2.2.2.1,dec_.2.2.2.2.1] using load _ dec_.2.2.2.2.2
#print axioms literal₂
end Paper7.QuantumGateLiterals
