import Paper7.NativeBinaryMultiply
import Paper7.NativeBinaryMapTemplate

/-! A single fixed loop printer generates the complete school-multiply
program from width, multiplier length, and source/destination addresses. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def stageRows (w a b d s j : ℕ) : List Row:=
  addRows w (acc d w j) (acc d w j) (acc d w j+w) s false++
  maskRows w a b (acc d w j+2*w)++
  addRows w (acc d w j+w) (acc d w j+2*w) (acc d w (j+1)) s false

theorem mul_range (w k a b d s : ℕ) :
    zeroRows w d++(List.range k).flatMap (fun j=>stageRows w a (b+(k-(j+1))) d s j)=mulRows w k a b d s := by
  induction k generalizing b with
  | zero=>simp [mulRows]
  | succ k ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc]
    have prev : (List.range k).flatMap (fun j=>stageRows w a (b+(k+1-(j+1))) d s j)=
        (List.range k).flatMap (fun j=>stageRows w a ((b+1)+(k-(j+1))) d s j):=by
      apply List.flatMap_congr
      intro j hj
      have less:=List.mem_range.mp hj
      have address : b+(k+1-(j+1))=(b+1)+(k-(j+1)):=by omega
      rw [address]
    rw [prev,ih]
    simp only [Nat.sub_self,Nat.add_zero,stageRows,mulRows,List.append_assoc]

def accTerm (d w j : Term k) : Term k:=d.plus (((Term.constant 3).times w).times j)

theorem acc_term (d w j : Term k) (v : Fin k→ℕ) :
    (accTerm d w j).eval v=acc (d.eval v) (w.eval v) (j.eval v) := by
  simp only [accTerm,Term.plus,Term.eval,Bin.eval,Term.times_value]
  rfl

def stageTemplate (w a b d s j : Term k) : Family k:=
  let p:=accTerm d w j
  .seq (addTemplate w p p (p.plus w) s false)
  (.seq (maskTemplate w a b (p.plus ((Term.constant 2).times w)))
    (addTemplate w (p.plus w) (p.plus ((Term.constant 2).times w)) (accTerm d w (j.plus (.constant 1))) s false))

theorem stage_template (w a b d s j : Term k) (v : Fin k→ℕ) :
    (stageTemplate w a b d s j).rows v=stageRows (w.eval v) (a.eval v) (b.eval v) (d.eval v) (s.eval v) (j.eval v) := by
  simp only [stageTemplate,Family.rows,add_template,mask_template,acc_term,Term.plus,Term.eval,Bin.eval,Term.times_value]
  simp only [stageRows,List.append_assoc]

def mulTemplate (w count a b d s : Term k) : Family k:=
  .seq (zeroTemplate w d) (.each count (stageTemplate w.up a.up
    (b.up.plus (count.up.minus ((Term.var (Fin.last k)).plus (.constant 1))))
    d.up s.up (.var (Fin.last k))))

theorem mul_template (w count a b d s : Term k) (v : Fin k→ℕ) :
    (mulTemplate w count a b d s).rows v=
      mulRows (w.eval v) (count.eval v) (a.eval v) (b.eval v) (d.eval v) (s.eval v) := by
  simp only [mulTemplate,Family.rows,zero_template,stage_template,Term.plus,Term.minus,Term.eval,Bin.eval,
    Term.lifted,extend,Fin.lastCases_last]
  exact mul_range ..

#print axioms mul_template
end Paper7.NativeBinary
