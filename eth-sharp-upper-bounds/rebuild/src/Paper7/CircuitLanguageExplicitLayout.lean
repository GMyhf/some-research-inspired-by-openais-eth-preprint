import Paper7.CircuitLanguageExplicitGate
import Paper7.CircuitLanguageResidueSegments

/-! Physical addresses for an explicitly listed primary-pin vector
followed by the original fixed-width C1 file, inside the verifier's
ordinary self-delimiting input/assignment pair. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict

structure Shape (α : Type) where
  w : α
  g : α
  B : α
def Shape.map (f : α→β) (s : Shape α):Shape β:=⟨f s.w,f s.g,f s.B⟩
def Shape.values (s : Shape (Term k)) (v : Fin k→ℕ):=s.map (Term.eval v)
structure Layout (α : Type) where
  rowWidth : α
  size : α
  pins : α
  tag : α
  inputs : α
  gates : α
  table : α
  out : α
  assignment : α

def positions (add mul : α→α→α) (literal : ℕ→α) (s : Shape α):Layout α:=
  let inc:=fun n=>add n (literal 1)
  let row:=add (literal 6) (mul (literal 2) s.B)
  let total:=add (inc s.w) (add (inc s.B) (add (mul (literal 3) s.B) (mul s.g row)))
  let pins:=inc total
  let tag:=add pins (inc s.w)
  let inputs:=add tag (inc s.B)
  let gates:=add inputs s.B
  let table:=add gates s.B
  let out:=add table (mul s.g row)
  ⟨row,total,pins,tag,inputs,gates,table,out,add out s.B⟩
def layout (s : Shape ℕ):=positions (·+·) (·*·) id s
def terms (s : Shape (Term k)):=positions Term.plus Term.times Term.constant s

def offset (first_ g i B : ℕ):=first_+(g-(i+1))*(6+2*B)
def gateAt (first_ g i B : Term k):=first_.plus ((g.minus (next i)).times ((.constant 6:Term k).plus ((.constant 2:Term k).times B)))
theorem gate_value (first_ g i B : Term k) (v : Fin k→ℕ):
    (gateAt first_ g i B).eval v=offset (first_.eval v) (g.eval v) (i.eval v) (B.eval v):=by
  simp only [gateAt,offset,Term.times_value,next,Term.plus,Term.minus,Term.eval,Bin.eval]

theorem span (first_ g i B : ℕ) (active : i<g):offset first_ g i B+6+2*B≤first_+g*(6+2*B):=by
  have le:g-(i+1)+1≤g:=by omega
  have prod:=Nat.mul_le_mul_right (6+2*B) le
  rw [Nat.succ_mul] at prod;unfold offset;omega

def word (C : CircuitEncoding.Circuit (Fin w)):=Fields.unary w++CircuitEncoding.Code.write C
def shape (C : CircuitEncoding.Circuit (Fin w)):Shape ℕ:=⟨w,C.gates,CircuitEncoding.Code.width w C.gates⟩
theorem word_length (C : CircuitEncoding.Circuit (Fin w)):(word C).length=(layout (shape C)).size:=by
  simp only [word,List.length_append,ResidueSegments.unary_length,CircuitEncoding.Code.size,layout,positions,shape,id_eq];ring

theorem dimensions (s : Shape ℕ) :
    let l:=layout s
    l.assignment=2*l.size+1 ∧ l.table+s.g*(6+2*s.B)+s.B=l.assignment ∧ s.w≤l.size ∧
    s.g≤l.size ∧ s.B≤l.size:=by
  dsimp [layout,positions]
  have g:s.g≤s.g*(6+2*s.B):=Nat.le_mul_of_pos_right _ (by omega)
  omega

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.dimensions

