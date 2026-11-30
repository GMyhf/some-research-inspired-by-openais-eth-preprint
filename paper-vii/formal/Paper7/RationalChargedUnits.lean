import Paper7.RationalChargedModel
import Paper7.FinitePrecisionUnitCircuit

/-! The same free-leaf compiler preserves genuine unit division in
finite quotient rings, rather than substituting a nonzero field test. -/
namespace Paper7.RationalCharged.Units
open SharedCircuit
open scoped Classical
variable {I A S:Type*} [CommRing A] [CommRing S]

def wireValue (φ:A→+*S) (x:I→A) {n:ℕ} (v:Fin n→S):Wire I A n→S
  | .input i=>φ (x i)
  | .constant c=>φ c
  | .ref i=>v i

def head (φ:A→+*S) (x:I→A) {n:ℕ}:Wire I A n→S
  | .input i=>φ (x i)
  | .constant c=>φ c
  | .ref _=>0

noncomputable def value (a b:S):Op→Option S
  | .add=>some (a+b)
  | .sub=>some (a-b)
  | .mul=>some (a*b)
  | .div=>if IsUnit b then some (a*Ring.inverse b) else none

noncomputable def nodeValue (φ:A→+*S) (x:I→A) {n:ℕ} (v:Fin n→S) (g:Node I A n):Option S:=
  value (wireValue φ x v g.left) (wireValue φ x v g.right) g.op

noncomputable def evaluate (φ:A→+*S) (x:I→A):{n:ℕ}→Program (Node I A) n→Option (Fin n→S)
  | _,.empty=>some Fin.elim0
  | _,.push p g=>do
      let old←evaluate φ x p
      let next←nodeValue φ x old g
      pure (Fin.cases next old)

noncomputable def run (φ:A→+*S) (t:Trace I A) (x:I→A):Option S:=
  (evaluate φ x t.body).map (fun v=>wireValue φ x v t.output)

theorem read_value {n m:ℕ} (r:Wire I A n) (φ:A→+*S) (x:I→A) (v:Fin m→S):
    UnitCircuit.value φ x r.read v=some (head φ x r):=by
  cases r <;>simp only [Wire.read,UnitCircuit.value,head,map_zero]

theorem read_eq {n m:ℕ} (r:Wire I A n) (φ:A→+*S) (x:I→A) (v:Fin m→S) (keep:Fin n→Fin m):
    Fin.cases (head φ x r) v (r.port keep)=wireValue φ x (v∘keep) r:=by
  cases r <;>rfl

theorem read_evaluated {n m:ℕ} (p:Program (RationalCircuit.Gate I A) m)
    (r:Wire I A n) (φ:A→+*S) (x:I→A) (v:Fin m→S) (hv:UnitCircuit.evaluate φ x p=some v):
    UnitCircuit.evaluate φ x (p.push r.read)=some (Fin.cases (head φ x r) v):=by
  rw [UnitCircuit.evaluate,hv]
  change (UnitCircuit.value φ x r.read v).bind (fun a=>some (Fin.cases a v:Fin (m+1)→S))=_
  rw [read_value]
  rfl

theorem gate_value {n:ℕ} (op:Op) (φ:A→+*S) (x:I→A) (v:Fin n→S) (i j:Fin n):
    UnitCircuit.value φ x (op.gate i j) v=value (v i) (v j) op:=by cases op <;>rfl

theorem compile_correct {n:ℕ} (p:Program (Node I A) n) (φ:A→+*S) (x:I→A) (old:Fin n→S)
    (ok:evaluate φ x p=some old):
    ∃v,UnitCircuit.evaluate φ x (compile p).body=some v ∧
      ∀i,v ((compile p).keep i)=old i:=by
  induction p with
  | empty=>exact ⟨Fin.elim0,rfl,fun i=>Fin.elim0 i⟩
  | @push n p g ih=>
    cases hp:evaluate φ x p with
    | none=>simp [evaluate,hp] at ok
    | some before=>
      cases hg:nodeValue φ x before g with
      | none=>simp [evaluate,hp,hg] at ok
      | some next=>
        have ho:old=Fin.cases next before:=by simpa [evaluate,hp,hg] using ok.symm
        subst old
        obtain ⟨v,hv,eq⟩:=ih before hp
        let c:=compile p
        let a:=c.body.push g.left.read
        let b:=a.push g.right.read
        let va:Fin (c.size+1)→S:=Fin.cases (head φ x g.left) v
        let vb:Fin (c.size+2)→S:=Fin.cases (head φ x g.right) va
        let i:=(g.left.port c.keep).succ
        let j:=g.right.port (fun k=>(c.keep k).succ)
        have ha:UnitCircuit.evaluate φ x a=some va:=read_evaluated _ _ _ _ _ hv
        have hb:UnitCircuit.evaluate φ x b=some vb:=read_evaluated _ _ _ _ _ ha
        have left:vb i=wireValue φ x before g.left:=by
          have map_eq:(v∘c.keep)=before:=funext eq
          exact (read_eq g.left φ x v c.keep).trans
            (congrArg (fun w:Fin n→S=>wireValue φ x w g.left) map_eq)
        have right:vb j=wireValue φ x before g.right:=by
          have map_eq:(va∘fun k=>(c.keep k).succ)=before:=funext eq
          exact (read_eq g.right φ x va (fun k=>(c.keep k).succ)).trans
            (congrArg (fun w:Fin n→S=>wireValue φ x w g.right) map_eq)
        have gate:UnitCircuit.value φ x (g.op.gate i j) vb=some next:=by
          rw [gate_value,left,right]
          exact hg
        refine ⟨Fin.cases next vb,?_,?_⟩
        · change UnitCircuit.evaluate φ x (b.push (g.op.gate i j))=_
          rw [UnitCircuit.evaluate,hb]
          change (UnitCircuit.value φ x (g.op.gate i j) vb).bind (fun a=>some (Fin.cases a vb:Fin (c.size+3)→S))=_
          rw [gate]
          rfl
        · intro k
          exact Fin.cases rfl (fun k=>eq k) k

theorem compiled_run (t:Trace I A) (φ:A→+*S) (x:I→A) (y:S) (good:run φ t x=some y):
    UnitCircuit.run φ t.compiled x=some y:=by
  cases h:evaluate φ x t.body with
  | none=>simp [run,h] at good
  | some old=>
    have result:wireValue φ x old t.output=y:=by simpa [run,h] using good
    obtain ⟨v,hv,eq⟩:=compile_correct t.body φ x old h
    have hp:=read_evaluated (compile t.body).body t.output φ x v hv
    change (UnitCircuit.evaluate φ x ((compile t.body).body.push t.output.read)).map
      (fun z=>z (t.output.port (compile t.body).keep))=some y
    rw [hp]
    change some (Fin.cases (head φ x t.output) v (t.output.port (compile t.body).keep))=some y
    rw [read_eq]
    have map_eq:(v∘(compile t.body).keep)=old:=funext eq
    rw [map_eq,result]

end Paper7.RationalCharged.Units
#print axioms Paper7.RationalCharged.Units.compile_correct
#print axioms Paper7.RationalCharged.Units.compiled_run
