import Paper7.LinearHamiltonian

/-! The actual shared Hamiltonian verifier can be written as a sequential
file of input, constant and two-operand truth gates. Each operand stores
its distance from the preceding gate in the original newest-first registers. -/
namespace Paper7.GlobalParityTruthRecords
open SharedCircuit TruthCNF TruthComposition
inductive Row (I:Type) where
  | input (i:I)
  | constant (b:Bool)
  | binary (f:Bool→Bool→Bool) (first second:ℕ)
def row {I:Type} {n:ℕ}:Gate I n→Row I
  | .input i=>.input i
  | .constant b=>.constant b
  | .binary f i j=>.binary f i.val j.val
def file {I:Type}:{n:ℕ}→Program (Gate I) n→List (Row I)
  | _,.empty=>[]
  | _,.push p g=>file p++[row g]
theorem size {I:Type} {n:ℕ} (p:Program (Gate I) n):(file p).length=n:=by
  induction p with | empty=>rfl | push p g ih=>simp [file,ih]
theorem shifts {I:Type} {n m:ℕ} (p:Program (Gate I) n) (q:Program (Gate I) m):
    (∀i,((append p q).old i).val=i.val+m) ∧ (∀j,((append p q).fresh j).val=j.val):=by
  induction q with
  | empty=>exact ⟨fun _=>rfl,fun i=>Fin.elim0 i⟩
  | push q g ih=>
    refine ⟨fun i=>?_,fun j=>Fin.cases rfl (fun a=>congrArg (·+1) (ih.2 a)) j⟩
    change ((append p q).old i).val+1=_;rw [ih.1];omega
theorem joined {I:Type} {n m:ℕ} (p:Program (Gate I) n) (q:Program (Gate I) m):
    file (append p q).body=file p++file q:=by
  induction q with
  | empty=>simp [append,file]
  | push q g ih=>
    have h:row (remap (append p q).fresh g)=row g:=by
      cases g with
      | input _=>rfl
      | constant _=>rfl
      | binary f i j=>simp only [remap,row,(shifts p q).2]
    change file (append p q).body++[_]=file p++(file q++[_])
    rw [ih,h,List.append_assoc]
theorem combine_ {I:Type} (op:Bool→Bool→Bool) (p q:Circuit I):
    file (combine op p q).body=file p.body++file q.body++[.binary op (p.output.val+q.length) q.output.val]:=by
  change file (append p.body q.body).body++[Row.binary _ _ _]=_
  rw [joined,(shifts p.body q.body).1,(shifts p.body q.body).2]
def mapped {I J:Type} (s:I→J):Row I→Row J
  | .input i=>.input (s i)
  | .constant b=>.constant b
  | .binary f i j=>.binary f i j
theorem fresh {I J:Type} (p:Program (Gate I) n) (s:J→I⊕Fin n) (q:Program (Gate J) m):
    ∀j,((TruthInlining.expand p s q).fresh j).val=j.val:=by
  induction q with
  | empty=>exact fun i=>Fin.elim0 i
  | push q g ih=>intro j;exact Fin.cases rfl (fun a=>congrArg (·+1) (ih a)) j
theorem renamed {I J:Type} (s:I→J) (q:Program (Gate I) m):
    file (TruthInlining.expand .empty (fun i=>Sum.inl (s i)) q).body=(file q).map (mapped s):=by
  induction q with
  | empty=>rfl
  | push q g ih=>
    let t:=TruthInlining.expand .empty (fun i=>Sum.inl (s i)) q
    have h:row (TruthInlining.gate (fun i=>Sum.inl (s i)) t.old t.fresh g)=mapped s (row g):=by
      cases g with
      | input _=>rfl
      | constant _=>rfl
      | binary f i j=>simp only [t,TruthInlining.gate,row,fresh,mapped]
    change file t.body++[_]=(file q++[_]).map _
    rw [List.map_append,ih,h];rfl
#print axioms joined
#print axioms renamed
end Paper7.GlobalParityTruthRecords
