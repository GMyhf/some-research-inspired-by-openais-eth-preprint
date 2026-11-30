import Paper7.NativeFamilyGuardRows
import Paper7.NativeBinaryAddTemplate

/-! The conditional RAM transformation is one fixed source template.
Its frozen control flag is allocated beyond a computed address ceiling. -/
namespace Paper7.NativeFamilyGuard
open NativeBinary NativeFamilyBounds WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def stepT (cap x y d:Term k) (lut:Fin 16):Family k:=
  .seq (gateTemplate x y (cap.plus (.constant 1)) (truth lut))
    (.seq (gateTemplate (cap.plus (.constant 1)) cap (cap.plus (.constant 1)) (· && ·))
      (.seq (gateTemplate d cap (cap.plus (.constant 2)) (fun x h=>x && !h))
        (gateTemplate (cap.plus (.constant 1)) (cap.plus (.constant 2)) d (· || ·))))

theorem step_printed (cap x y d:Term k) (lut:Fin 16) (v:Fin k→ℕ):
    (stepT cap x y d lut).rows v=step (cap.eval v) ⟨x.eval v,y.eval v,d.eval v,lut⟩:=by
  simp only [stepT,Family.rows,gateTemplate,step,gate,Term.plus,Term.eval,Bin.eval,
    List.cons_append,List.nil_append]

def bodyT:{k:ℕ}→Family k→Term k→Family k
  | _,.empty,_=>.empty
  | _,.gate x y d o,cap=>stepT cap x y d o
  | _,.seq a b,cap=>.seq (bodyT a cap) (bodyT b cap)
  | _,.each n a,cap=>.each n (bodyT a cap.up)
  | _,.branch x y a b,cap=>.branch x y (bodyT a cap) (bodyT b cap)
  | _,.local_ x a,cap=>.local_ x (bodyT a cap.up)

theorem body_printed (F:Family k) (cap:Term k) (v:Fin k→ℕ):
    (bodyT F cap).rows v=body (cap.eval v) (F.rows v):=by
  induction F with
  | empty=>rfl
  | gate x y d o=>
    simpa only [bodyT,Family.rows,body,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      step_printed cap x y d o v
  | seq a b ih jh=>simp only [bodyT,Family.rows,ih,jh,body,List.flatMap_append]
  | each n a ih=>simp only [bodyT,Family.rows,ih,Term.lifted,body,List.flatMap_assoc]
  | branch x y a b ih jh=>
    simp only [bodyT,Family.rows,ih,jh]
    split <;> rfl
  | local_ x a ih=>simp only [bodyT,Family.rows,ih,Term.lifted]

def parameterList:List (Fin k)→Term k
  | []=>.constant 0
  | i::is=>(Term.var i).plus (parameterList is)

theorem parameter_bound (is:List (Fin k)) (v:Fin k→ℕ) (i:Fin k) (hi:i∈is):
    v i≤(parameterList is).eval v:=by
  induction is with
  | nil=>simp at hi
  | cons a is ih=>
    rcases List.mem_cons.mp hi with rfl|later
    · change v i≤v i+_;omega
    · exact (ih later).trans (Nat.le_add_left ..)

def parameters (k:ℕ):Term k:=parameterList (List.finRange k)
theorem parameters_bound (v:Fin k→ℕ) (i:Fin k):v i≤(parameters k).eval v:=
  parameter_bound _ v i (List.mem_finRange i)

def ceiling (F:Family k) (flag:Term k):Term k:=
  (feeTerm (parameters k) (familyFee F)).plus (flag.plus (.constant 1))

theorem inside_ceiling (F:Family k) (flag:Term k) (v:Fin k→ℕ):
    Inside ((ceiling F flag).eval v) (F.rows v):=by
  have bound:=family_bound F v ((parameters k).eval v) (parameters_bound v)
  intro r hr
  have row_:=bound r hr
  simp only [ceiling,Term.plus,Term.eval,Bin.eval,fee_term]
  omega

def template (F:Family k) (flag:Term k):Family k:=
  let cap:=ceiling F flag
  .seq (gateTemplate flag flag cap (fun x _=>x)) (bodyT F cap)

theorem printed (F:Family k) (flag:Term k) (v:Fin k→ℕ):
    (template F flag).rows v=code ((ceiling F flag).eval v) (flag.eval v) (F.rows v):=by
  simp only [template,Family.rows,gateTemplate,body_printed,code,gate,List.singleton_append]

theorem executed (F:Family k) (flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (j:ℕ) (hj:j<(ceiling F flag).eval v):
    rows 0 m ((template F flag).rows v) j=
      if m (flag.eval v) then rows 0 m (F.rows v) j else m j:=by
  rw [printed]
  exact value _ _ _ _ (inside_ceiling F flag v) j hj

#print axioms inside_ceiling
#print axioms executed
end Paper7.NativeFamilyGuard
