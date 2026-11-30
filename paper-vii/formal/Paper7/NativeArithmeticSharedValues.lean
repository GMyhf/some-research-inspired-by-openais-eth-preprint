import Paper7.NativeArithmeticSharedCode

namespace Paper7.NativeArithmeticFile.Shared
open FinitePrecision SharedCircuit

theorem one_value (w : ℕ) (s : ℕ→Word w) : (one w).value s=1:=rfl

theorem gate_value (w n g : ℕ) (a : ArithGate (Fin n) (Word w) g)
    (s : ℕ→Word w) (x : Fin n→Bool) (old : Fin g→Word w)
    (zero : s 0=0) (input : ∀i,s (18*(i.val+1))=NativeBoolean.bit (x i))
    (previous : ∀i,s (address n g i)=old i) :
    (gate w n g a).value (Function.update s (bank n+2*g) 1)=
      ArithGate.interpret (NativeBoolean.bit ∘ x) a old := by
  have h0 : Function.update s (bank n+2*g) 1 0=0:=by
    rw [Function.update_of_ne (by have h:=bank_positive n;omega),zero]
  have hin (i : Fin n) : Function.update s (bank n+2*g) 1 (18*(i.val+1))=NativeBoolean.bit (x i):=by
    rw [Function.update_of_ne (by have h:=input_inside n i;omega),input]
  have hold (i : Fin g) : Function.update s (bank n+2*g) 1 (address n g i)=old i:=by
    rw [Function.update_of_ne (by have h:=address_inside n g i;omega),previous]
  cases a with
  | input i=>change _+_=NativeBoolean.bit (x i);dsimp only [gate];rw [hin,h0,add_zero]
  | constant c=>rfl
  | add i j=>change _+_=old i+old j;dsimp only [gate];rw [hold,hold]
  | sub i j=>change _-_=old i-old j;dsimp only [gate];rw [hold,hold]
  | mul i j=>change _*_=old i*old j;dsimp only [gate];rw [hold,hold]
  | oneMinus i=>change _-_=1-old i;dsimp only [gate];rw [Function.update_self,hold]

theorem address_zero (n g : ℕ) : address n (g+1) 0=bank n+2*g+1:=by
  simp only [address,Fin.val_zero];omega

theorem address_succ (n g : ℕ) (i : Fin g) : address n (g+1) i.succ=address n g i:=by
  simp only [address,Fin.val_succ]
  have h:=i.isLt
  omega

theorem compile_values (w n : ℕ) {g : ℕ} (p : Program (ArithGate (Fin n) (Word w)) g)
    (x : Fin n→Bool) (i : Fin g) :
    run (bank n) (compile w n p) (NativeBoolean.bankWord n x) (address n g i)=
      p.values (NativeBoolean.bit ∘ x) i := by
  induction p with
  | empty=>exact i.elim0
  | @push g p a ih=>
    let s:=run (bank n) (compile w n p) (NativeBoolean.bankWord (R:=Word w) n x)
    have positive:=bank_positive n
    have zero : s 0=0:=
      (run_old (bank n) (compile w n p) _ 0 positive).trans (NativeBoolean.bank_zero n x 0 (by omega))
    have input (j : Fin n) : s (18*(j.val+1))=NativeBoolean.bit (x j):=by
      rw [show s (18*(j.val+1))=NativeBoolean.bankWord n x (18*(j.val+1)) from
        run_old (bank n) (compile w n p) _ _ (input_inside n j)]
      simpa only [Nat.add_zero] using NativeBoolean.bank_literal (R:=Word w) n x j 0 (by omega)
    have step:=gate_value w n g a s x (p.values (NativeBoolean.bit ∘ x)) zero input ih
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [compile,run_append,compile_length,address_zero]
      simp only [run,one_value]
      rw [Function.update_self]
      exact step
    · rw [compile,run_append,compile_length,address_succ]
      simp only [run,one_value]
      rw [Function.update_of_ne (by have h:=address_inside n g j;omega),
        Function.update_of_ne (by have h:=address_inside n g j;omega)]
      exact ih j

#print axioms compile_values
end Paper7.NativeArithmeticFile.Shared
