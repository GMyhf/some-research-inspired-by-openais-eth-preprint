import Paper7.NativeBooleanBankSources

/-! One public bounded-loop template creates the full original-input bank. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem initialize_append (w : ℕ) (xs ys : List (Option ℕ)) (bank : ℕ) :
    initializeRows w (xs++ys) bank=
      initializeRows w xs bank++initializeRows w ys (bank+xs.length*w) := by
  induction xs generalizing bank with
  | nil=>simp only [List.nil_append,initializeRows,List.length_nil,Nat.zero_mul,Nat.add_zero]
  | cons x xs ih=>
    simp only [List.cons_append,initializeRows,ih,List.length_cons,List.append_assoc]
    congr 2
    congr 1
    ring

theorem initialize_replicate (w count bank : ℕ) (o : Option ℕ) :
    initializeRows w (List.replicate count o) bank=
      (List.range count).flatMap (fun j=>sourceRows w (bank+j*w) o) := by
  induction count generalizing bank with
  | zero=>rfl
  | succ count ih=>
    rw [List.replicate_succ,initializeRows,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [Nat.zero_mul,Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro j hj
    congr 1
    simp only [Nat.succ_eq_add_one]
    ring

theorem bank_rows (w raw n bank : ℕ) :
    initializeRows w (NativeBoolean.bankSources raw n) bank=
      initializeRows w (List.replicate 18 none) bank++
      (List.range n).flatMap (fun i=>initializeRows w (List.replicate 18 (some (raw+i))) (bank+18*(i+1)*w)) := by
  induction n with
  | zero=>simp only [NativeBoolean.bankSources,List.range_zero,List.flatMap_nil,List.append_nil]
  | succ n ih=>
    rw [NativeBoolean.bankSources,initialize_append,ih,NativeBoolean.bank_sources_length,
      List.range_succ,List.flatMap_append,List.flatMap_singleton,List.append_assoc]

def bankTemplate (n w raw bank : Term k) : Family k:=
  let i:Term (k+1):=.var (Fin.last k)
  let j:Term (k+2):=.var (Fin.last (k+1))
  .seq (.each (.constant 18) (zeroTemplate w.up (bank.up.plus (i.times w.up))))
    (.each n (.each (.constant 18)
      (bitTemplate w.up.up (raw.up.plus i).up
        ((bank.up.plus (((Term.constant 18).times (i.plus (.constant 1))).times w.up)).up.plus (j.times w.up.up)))))

theorem bank_template (n w raw bank : Term k) (v : Fin k→ℕ) :
    (bankTemplate n w raw bank).rows v=
      initializeRows (w.eval v) (NativeBoolean.bankSources (raw.eval v) (n.eval v)) (bank.eval v) := by
  rw [bank_rows]
  simp only [bankTemplate,Family.rows,zero_template,bit_template,Term.eval,Term.plus,Term.times_value,
    Term.lifted,Bin.eval,extend,Fin.lastCases_last]
  rw [initialize_replicate]
  congr 1
  apply List.flatMap_congr
  intro i hi
  rw [initialize_replicate]
  apply List.flatMap_congr
  intro j hj
  rfl

#print axioms bank_template
end Paper7.NativeBinary
