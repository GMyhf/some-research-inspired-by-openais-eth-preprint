import Paper7.QuadraticVerifierSelectedPaths

/-! The actual cut equations themselves have ordinary gate tables.
Each copied source record preserves its predecessor addresses; a cut
only changes the record to the appropriate new input name. -/

namespace Paper7.QuadraticVerifier.SelectedCircuit
open SharedCircuit TruthCNF TruthComposition Selected
variable {I J : Type} {n : ℕ}

def rename (f : I→J) : Gate I n→Gate J n
  | .input i=>.input (f i)
  | .constant b=>.constant b
  | .binary op i j=>.binary op i j

theorem rename_value (f : I→J) (g : Gate I n) (x : J→Bool) (v : Fin n→Bool) :
    (rename f g).value x v=g.value (x∘f) v := by cases g <;> rfl

def compile : {n : ℕ}→Program (Gate I) n→(c : Fin n→Bool)→
    (I→J)→(Sel c→J)→Program (Gate J) n
  | _,.empty,_,_,_=>.empty
  | _,.push p g,c,inputs,names=>
    .push (compile p (fun i=>c i.succ) inputs (fun i=>names ⟨i.val.succ,i.property⟩))
      (if h:c 0=true then .input (names ⟨0,h⟩) else rename inputs g)

theorem compile_run (p : Program (Gate I) n) (c : Fin n→Bool) (inputs : I→J)
    (names : Sel c→J) (x : J→Bool) :
    (compile p c inputs names).run (Gate.value x)=evaluate p c (x∘inputs) (x∘names) := by
  induction p with
  | empty=>rfl
  | @push n p g ih=>
    have old:=ih (fun i=>c i.succ) (fun i=>names ⟨i.val.succ,i.property⟩)
    funext i;refine Fin.cases ?_ (fun i=>congrFun old i) i
    by_cases cut:c 0=true
    · simp only [compile,Program.run,dif_pos cut,Fin.cases_zero,Gate.value,
        evaluate,Fin.cons_zero,Function.comp_apply]
    · simp only [compile,Program.run,dif_neg cut,Fin.cases_zero,rename_value,old,
        evaluate,Fin.cons_zero]
      rfl

def originalGate : {n : ℕ}→Program (Gate I) n→Fin n→Gate I n
  | _,.empty=>Fin.elim0
  | _,.push p g=>Fin.cons (remap Fin.succ g) (fun i=>remap Fin.succ (originalGate p i))

theorem original_value (p : Program (Gate I) n) (x : I→Bool) (v : Fin n→Bool)
    (j : Fin n) : (originalGate p j).value x v=expected p x v j := by
  induction p with
  | empty=>exact Fin.elim0 j
  | @push n p g ih=>
    refine Fin.cases ?_ (fun j=>?_) j
    · simp only [originalGate,Fin.cons_zero,remap_value,expected]
      rfl
    · simpa only [originalGate,Fin.cons_succ,remap_value,expected] using ih (fun i=>v i.succ) j

def cutProgram (p : Program (Gate I) n) (c : Fin n→Bool) : Program (Gate (I⊕Sel c)) n :=
  compile p c Sum.inl Sum.inr

theorem cut_run (p : Program (Gate I) n) (c : Fin n→Bool) (x : I→Bool) (z : Sel c→Bool) :
    (cutProgram p c).run (Gate.value (Sum.elim x z))=evaluate p c x z :=
  compile_run p c Sum.inl Sum.inr (Sum.elim x z)

def row (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool) : Sel c ⊕ Unit→Circuit (I⊕Sel c)
  | .inl j=>⟨n+2,((cutProgram p c).push (rename Sum.inl (originalGate p j.val))).push
      (.binary Bool.xor j.val.succ 0),0⟩
  | .inr _=>⟨n+1,(cutProgram p c).push (.binary (fun a _=>!a) o o),0⟩

theorem xor_bit (a b : Bool) : GateRows.bit (Bool.xor a b)=GateRows.bit a+GateRows.bit b := by
  cases a <;> cases b <;> decide

theorem not_bit (a : Bool) : GateRows.bit (!a)=1+GateRows.bit a := by cases a <;> decide

theorem row_eval (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool)
    (x : I→Bool) (z : Sel c→Bool) (j : Sel c⊕Unit) :
    GateRows.bit ((row p o c j).eval (Sum.elim x z))=Selected.equation p o c x z j := by
  cases j with
  | inl j=>
    change GateRows.bit (Bool.xor
      ((cutProgram p c).run (Gate.value (Sum.elim x z)) j.val)
      ((rename Sum.inl (originalGate p j.val)).value (Sum.elim x z)
        ((cutProgram p c).run (Gate.value (Sum.elim x z)))))=_
    rw [rename_value,cut_run,xor_bit,original_value,selected_value p c x z j.val j.property]
    rfl
  | inr _=>
    change GateRows.bit (!((cutProgram p c).run (Gate.value (Sum.elim x z)) o))=_
    rw [cut_run,not_bit]
    rfl

theorem row_gates (p : Program (Gate I) n) (o : Fin n) (c : Fin n→Bool)
    (j : Sel c⊕Unit) : (row p o c j).length≤n+2 := by cases j <;> simp [row]

#print axioms compile_run
#print axioms row_eval
#print axioms row_gates
end Paper7.QuadraticVerifier.SelectedCircuit
