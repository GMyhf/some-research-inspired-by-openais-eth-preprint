import Paper7.NativeBinaryEquality
import Paper7.NativeBinaryAddTemplate

/-! Equality has a fixed source printer with its actual bit visits. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def equalColumnT (a b s:Term k):Family k:=
  .seq (gateTemplate a b (s.plus (.constant 1)) (· == ·))
    (gateTemplate s (s.plus (.constant 1)) s (· && ·))

theorem equal_column_printed (a b s:Term k) (v:Fin k→ℕ):
    (equalColumnT a b s).rows v=equalColumn (a.eval v) (b.eval v) (s.eval v):=by
  simp only [equalColumnT,Family.rows,gateTemplate,Term.plus,Term.eval,Bin.eval,
    equalColumn,gate,List.cons_append,List.nil_append]

theorem equal_range (w a b s:ℕ):
    (List.range w).flatMap (fun i=>equalColumn (a+i) (b+i) s)=equalLoop w a b s:=by
  induction w generalizing a b with
  | zero=>rfl
  | succ w ih=>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,equalLoop]
    simp only [Nat.add_zero]
    congr 1
    convert ih (a+1) (b+1) using 1
    congr 1
    funext i
    simp [Nat.add_comm,Nat.add_left_comm]

def equalTemplate (w a b s:Term k):Family k:=
  .seq (gateTemplate (.constant 0) (.constant 0) s (fun _ _=>true))
    (.each w (equalColumnT (a.up.plus (.var (Fin.last k)))
      (b.up.plus (.var (Fin.last k))) s.up))

theorem equal_printed (w a b s:Term k) (v:Fin k→ℕ):
    (equalTemplate w a b s).rows v=equalRows (w.eval v) (a.eval v) (b.eval v) (s.eval v):=by
  simp only [equalTemplate,Family.rows,equal_column_printed,gateTemplate,Term.eval,Term.plus,
    Term.lifted,Bin.eval,extend,Fin.lastCases_last,List.singleton_append]
  rw [equal_range]
  rfl

#print axioms equal_printed
end Paper7.NativeBinary
