import Paper7.RationalChargedModel

/-! The free-leaf normalization preserves every successful original
execution, including the nonzero denominator tests, on the same input. -/
namespace Paper7.RationalCharged
open SharedCircuit
open scoped Classical
variable {I F:Type*} [Field F]

def Wire.head {n:ℕ} (x:I→F):Wire I F n→F
  | .input i=>x i
  | .constant c=>c
  | .ref _=>0

theorem Wire.read_value {n m:ℕ} (r:Wire I F n) (x:I→F) (v:Fin m→F):
    r.read.value x v=some (r.head x):=by cases r <;>rfl

theorem Wire.read_eq {n m:ℕ} (r:Wire I F n) (x:I→F) (v:Fin m→F) (keep:Fin n→Fin m):
    Fin.cases (r.head x) v (r.port keep)=r.value x (v∘keep):=by
  cases r <;>rfl

theorem read_evaluated {n m:ℕ} (p:Program (RationalCircuit.Gate I F) m)
    (r:Wire I F n) (x:I→F) (v:Fin m→F) (hv:RationalCircuit.evaluate x p=some v):
    RationalCircuit.evaluate x (p.push r.read)=some (Fin.cases (r.head x) v):=by
  rw [RationalCircuit.evaluate,hv]
  change (r.read.value x v).bind (fun a=>some (Fin.cases a v:Fin (m+1)→F))=_
  rw [Wire.read_value]
  rfl

theorem Op.gate_value {n:ℕ} (op:Op) (x:I→F) (v:Fin n→F) (i j:Fin n):
    (op.gate i j).value x v=op.value (v i) (v j):=by cases op <;>rfl

theorem compile_correct {n:ℕ} (p:Program (Node I F) n) (x:I→F) (old:Fin n→F)
    (ok:evaluate x p=some old):
    ∃v,RationalCircuit.evaluate x (compile p).body=some v ∧
      ∀i,v ((compile p).keep i)=old i:=by
  induction p with
  | empty=>exact ⟨Fin.elim0,rfl,fun i=>Fin.elim0 i⟩
  | @push n p g ih=>
    cases hp:evaluate x p with
    | none=>simp [evaluate,hp] at ok
    | some before=>
      cases hg:g.value x before with
      | none=>simp [evaluate,hp,hg] at ok
      | some next=>
        have ho:old=Fin.cases next before:=by simpa [evaluate,hp,hg] using ok.symm
        subst old
        obtain ⟨v,hv,eq⟩:=ih before hp
        let c:=compile p
        let a:=c.body.push g.left.read
        let b:=a.push g.right.read
        let va:Fin (c.size+1)→F:=Fin.cases (g.left.head x) v
        let vb:Fin (c.size+2)→F:=Fin.cases (g.right.head x) va
        let i:=(g.left.port c.keep).succ
        let j:=g.right.port (fun k=>(c.keep k).succ)
        have ha:RationalCircuit.evaluate x a=some va:=read_evaluated _ _ _ _ hv
        have hb:RationalCircuit.evaluate x b=some vb:=read_evaluated _ _ _ _ ha
        have left:vb i=g.left.value x before:=by
          have map_eq:(v∘c.keep)=before:=funext eq
          exact (Wire.read_eq g.left x v c.keep).trans
            (congrArg (fun w:Fin n→F=>g.left.value x w) map_eq)
        have right:vb j=g.right.value x before:=by
          have map_eq:(va∘fun k=>(c.keep k).succ)=before:=funext eq
          exact (Wire.read_eq g.right x va (fun k=>(c.keep k).succ)).trans
            (congrArg (fun w:Fin n→F=>g.right.value x w) map_eq)
        have gate:(g.op.gate i j).value x vb=some next:=by
          rw [Op.gate_value,left,right]
          exact hg
        refine ⟨Fin.cases next vb,?_,?_⟩
        · change RationalCircuit.evaluate x (b.push (g.op.gate i j))=_
          rw [RationalCircuit.evaluate,hb]
          change ((g.op.gate i j).value x vb).bind (fun a=>some (Fin.cases a vb:Fin (c.size+3)→F))=_
          rw [gate]
          rfl
        · intro k
          exact Fin.cases rfl (fun k=>eq k) k

theorem Trace.compiled_run (t:Trace I F) (x:I→F) (y:F) (good:t.run x=some y):
    t.compiled.run x=some y:=by
  cases h:evaluate x t.body with
  | none=>simp [Trace.run,h] at good
  | some old=>
    have result:t.output.value x old=y:=by simpa [Trace.run,h] using good
    obtain ⟨v,hv,eq⟩:=compile_correct t.body x old h
    have hp:=read_evaluated (compile t.body).body t.output x v hv
    change (RationalCircuit.evaluate x ((compile t.body).body.push t.output.read)).map
      (fun z=>z (t.output.port (compile t.body).keep))=some y
    rw [hp]
    change some (Fin.cases (t.output.head x) v (t.output.port (compile t.body).keep))=some y
    rw [Wire.read_eq]
    have map_eq:(v∘(compile t.body).keep)=old:=funext eq
    rw [map_eq,result]

end Paper7.RationalCharged
#print axioms Paper7.RationalCharged.compile_correct
#print axioms Paper7.RationalCharged.Trace.compiled_run
