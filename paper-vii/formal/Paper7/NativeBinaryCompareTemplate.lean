import Paper7.NativeBinaryCompare
import Paper7.WordMultiTapeUniformFamily

/-! A fixed polynomial-time physical threshold test, including actual
word visits, comparison-bit initialization, and genuine halting. -/
set_option maxRecDepth 10000
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def compareColumnTemplate (a b s : Term k) : Family k:=
  .seq (gateTemplate a b (s.plus (.constant 1)) (fun x y=>!x && y))
    (.seq (gateTemplate a b (s.plus (.constant 2)) (· == ·))
      (.seq (gateTemplate (s.plus (.constant 2)) s (s.plus (.constant 2)) (· && ·))
        (gateTemplate (s.plus (.constant 1)) (s.plus (.constant 2)) s (· || ·))))

theorem compare_column_template (a b s : Term k) (v : Fin k→ℕ) :
    (compareColumnTemplate a b s).rows v=compareColumn (a.eval v) (b.eval v) (s.eval v) := by
  simp only [compareColumnTemplate,Family.rows,gateTemplate,Term.plus,Term.eval,Bin.eval,
    compareColumn,gate,List.cons_append,List.nil_append]

theorem compare_range (w a b s : ℕ) :
    (List.range w).flatMap (fun i=>compareColumn (a+i) (b+i) s)=compareRows w a b s := by
  induction w generalizing a b with
  | zero=>rfl
  | succ w ih=>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,compareRows]
    simp only [Nat.add_zero]
    congr 1
    convert ih (a+1) (b+1) using 1
    congr 1
    funext i
    simp [Nat.add_comm,Nat.add_left_comm]

def lessTemplate (w a b s : Term k) : Family k:=
  .seq (gateTemplate (.constant 0) (.constant 0) s (fun _ _=>false))
    (.each w (compareColumnTemplate (a.up.plus (.var (Fin.last k))) (b.up.plus (.var (Fin.last k))) s.up))

theorem less_template (w a b s : Term k) (v : Fin k→ℕ) :
    (lessTemplate w a b s).rows v=lessRows (w.eval v) (a.eval v) (b.eval v) (s.eval v) := by
  simp only [lessTemplate,Family.rows,compare_column_template,gateTemplate,Term.eval,Term.plus,
    Term.lifted,Bin.eval,extend,Fin.lastCases_last,List.singleton_append]
  rw [compare_range]
  rfl

@[irreducible] def comparison : Family 4:=lessTemplate (.var 0) (.var 1) (.var 2) (.var 3)

theorem physical_comparison :
    ∃C e : ℕ,∀(v : Fin 4→ℕ) (N : ℕ),(∀i,v i≤N)→∀(m : ℤ→Bool) (x y : ℕ),
      v 1+v 0≤v 3 → v 2+v 0≤v 3 → x<2^(v 0) → y<2^(v 0) →
      view m (v 1) (v 0)=BitStream.low (v 0) x [] → view m (v 2) (v 0)=BitStream.low (v 0) y [] →
      ∃t,t≤C*(N+1)^e ∧
      let R:=WordSimulation.MultiTape.run comparison.machine (comparison.boot v m) t
      R.tape ((RecordSource.Physical.Producer.rear (4+comparison.recordPrinter.scratch)).slot 3) (v 3) 0=decide (x<y) ∧
      comparison.machine.table[code (read R)]=none := by
  obtain ⟨C,e,physical⟩:=comparison.physical
  refine ⟨C,e,?_⟩
  intro v N bound m x y ha hb hx hy ax by_
  obtain ⟨t,ht,mem,halt⟩:=physical v N bound m
  have template : comparison.rows v=lessRows (v 0) (v 1) (v 2) (v 3):=by
    rw [comparison,less_template]
    rfl
  refine ⟨t,ht,?_,halt⟩
  rw [mem,template]
  exact less_value _ _ _ _ _ _ _ ha hb hx hy ax by_

#print axioms physical_comparison
end Paper7.NativeBinary
