import Paper7.NativeBinaryAdd

/-! A fixed finite loop template prints all full-adder rows, including
unary operand fields. No width-dependent Boolean code is supplied. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def gateTemplate (a b d : Term k) (f : Bool→Bool→Bool) : Family k:=.gate a b d (mask f)
def columnTemplate (a b d s : Term k) : Family k:=
  .seq (gateTemplate a b (s.plus (.constant 1)) xor)
  (.seq (gateTemplate a b (s.plus (.constant 2)) (· && ·))
  (.seq (gateTemplate (s.plus (.constant 1)) s d xor)
  (.seq (gateTemplate (s.plus (.constant 1)) s (s.plus (.constant 3)) (· && ·))
        (gateTemplate (s.plus (.constant 2)) (s.plus (.constant 3)) s (· || ·)))))

theorem column_template (a b d s : Term k) (v : Fin k→ℕ) :
    (columnTemplate a b d s).rows v=columnRows (a.eval v) (b.eval v) (d.eval v) (s.eval v) := by
  simp [columnTemplate,gateTemplate,Family.rows,Term.plus,Term.eval,Bin.eval,columnRows,gate]

def rippleTemplate (w a b d s : Term k) : Family k:=
  .each w (columnTemplate (a.up.plus (.var (Fin.last k)))
    (b.up.plus (.var (Fin.last k))) (d.up.plus (.var (Fin.last k))) s.up)

theorem ripple_range (w a b d s : ℕ) :
    (List.range w).flatMap (fun i=>columnRows (a+i) (b+i) (d+i) s)=rippleRows w a b d s := by
  induction w generalizing a b d with
  | zero=>rfl
  | succ w ih=>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,rippleRows]
    simp only [Nat.add_zero]
    congr 1
    convert ih (a+1) (b+1) (d+1) using 1
    congr 1
    funext i
    simp [Nat.add_left_comm,Nat.add_comm]

theorem ripple_template (w a b d s : Term k) (v : Fin k→ℕ) :
    (rippleTemplate w a b d s).rows v=
      rippleRows (w.eval v) (a.eval v) (b.eval v) (d.eval v) (s.eval v) := by
  simp only [rippleTemplate,Family.rows,column_template,Term.plus,Term.eval,Bin.eval,Term.lifted,
    extend,Fin.lastCases_last]
  exact ripple_range ..

def addTemplate (w a b d s : Term k) (c : Bool) : Family k:=
  .seq (gateTemplate (.constant 0) (.constant 0) s (fun _ _=>c)) (rippleTemplate w a b d s)

theorem add_template (w a b d s : Term k) (c : Bool) (v : Fin k→ℕ) :
    (addTemplate w a b d s c).rows v=
      addRows (w.eval v) (a.eval v) (b.eval v) (d.eval v) (s.eval v) c := by
  simp only [addTemplate,Family.rows,ripple_template,gateTemplate,List.singleton_append]
  rfl

#print axioms add_template
end Paper7.NativeBinary
