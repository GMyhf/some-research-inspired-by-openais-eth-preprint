import Paper7.WordMultiTapeRowTemplate
import Paper7.WordMultiTapeRowRelocation

/-! A fixed row family can execute in a disjoint physical window with
parameters computed from the surrounding program. Every read and write
moves by the same public offset. The prefix remains available to later
phases, including when the embedded program uses temporary storage. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.Window
open Interpreter

def term (p : Fin k→Term d):Term k→Term d
  | .var i=>p i | .constant n=>.constant n | .bin o a b=>.bin o (term p a) (term p b)
def args (p : Fin k→Term d) (v : Fin d→ℕ):Fin k→ℕ:=fun i=>(p i).eval v
def raise (p : Fin k→Term d):Fin (k+1)→Term (d+1):=
  Fin.lastCases (.var (Fin.last d)) (fun i=>(p i).up)
theorem term_value (p : Fin k→Term d) (x : Term k) (v : Fin d→ℕ):(term p x).eval v=x.eval (args p v):=by
  induction x <;> simp_all [term,Term.eval,args]
theorem raise_value (p : Fin k→Term d) (v : Fin d→ℕ) (j : ℕ):args (raise p) (extend v j)=extend (args p v) j:=by
  funext i;refine Fin.lastCases ?_ (fun z=>?_) i
  · simp [args,raise,Term.eval,extend]
  · change (raise p z.castSucc).eval (extend v j)=extend (args p v) j z.castSucc
    rw [raise,Fin.lastCases_castSucc,Term.lifted];simp [extend,args]

def place : {k d : ℕ}→Family k→(Fin k→Term d)→Term d→Family d
  | _,_,.empty,_,_=>.empty
  | _,_,.gate x y z l,p,b=>.gate (b.plus (term p x)) (b.plus (term p y)) (b.plus (term p z)) l
  | _,_,.seq a c,p,b=>.seq (place a p b) (place c p b)
  | _,_,.each n a,p,b=>.each (term p n) (place a (raise p) b.up)
  | _,_,.branch x y a c,p,b=>.branch (term p x) (term p y) (place a p b) (place c p b)
  | _,_,.local_ x a,p,b=>.local_ (term p x) (place a (raise p) b.up)

theorem source_rows (A : Family k) (p : Fin k→Term d) (b : Term d) (v : Fin d→ℕ):
    (place A p b).rows v=(A.rows (args p v)).map (Flat.relocate (b.eval v+·)):=by
  induction A generalizing d with
  | empty=>rfl
  | gate x y z l=>simp only [place,Family.rows,Term.plus,Term.eval,Bin.eval,term_value,List.map_cons,List.map_nil,Flat.relocate]
  | seq a c h k=>simp only [place,Family.rows,h,k,List.map_append]
  | each n a h=>simp only [place,Family.rows,term_value,h,raise_value,Term.lifted,List.map_flatMap]
  | branch x y a c h k=>simp only [place,Family.rows,term_value,h,k];split <;> rfl
  | local_ x a h=>simp only [place,Family.rows,h,raise_value,term_value,Term.lifted]

theorem run_exact (A : Family k) (p : Fin k→Term d) (b : Term d) (v : Fin d→ℕ) (old src : ℤ→Bool)
    (h:Flat.Corresponds (b.eval v+·) old src):
    let out:=Interpreter.rows 0 old ((place A p b).rows v)
    Flat.Corresponds (b.eval v+·) out (Interpreter.rows 0 src (A.rows (args p v))) ∧ ∀j<b.eval v,out j=old j:=by
  rw [source_rows]
  refine ⟨Flat.relocated _ _ old src h (fun _ _ _ eq=>Nat.add_left_cancel eq),?_⟩
  apply Flat.unchanged
  intro r hr;obtain ⟨s,_,rfl⟩:=List.mem_map.mp hr
  exact Nat.le_add_right ..

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.Window
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.Window.run_exact
