import Paper7.NativeBinarySelect
import Paper7.NativeBinaryMapTemplate

/-! Uniform public-address templates for actual predecessor selection. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def joinTemplate (w a b d : Term k) : Family k:=
  mapTemplate w (a.up.plus (.var (Fin.last k))) (b.up.plus (.var (Fin.last k))) d (· || ·)

theorem join_template (w a b d : Term k) (v : Fin k→ℕ) :
    (joinTemplate w a b d).rows v=joinRows (w.eval v) (a.eval v) (b.eval v) (d.eval v) := by
  simp only [joinTemplate,map_template,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  rfl

def selectStage (w a flags d j : ℕ) : List Row:=
  maskRows w a (flags+j) (selectedAt d w j+w)++
  joinRows w (selectedAt d w j) (selectedAt d w j+w) (selectedAt d w (j+1))

theorem select_range (w k : ℕ) (A : ℕ→ℕ) (flags d : ℕ) :
    zeroRows w d++(List.range k).flatMap (fun j=>selectStage w (A j) flags d j)=selectRows w k A flags d := by
  induction k with
  | zero=>simp [selectRows]
  | succ k ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc,ih]
    simp only [selectRows,selectStage,List.append_assoc]

def selectedTerm (d w j : Term k) : Term k:=d.plus (((Term.constant 2).times w).times j)

theorem selected_term (d w j : Term k) (v : Fin k→ℕ) :
    (selectedTerm d w j).eval v=selectedAt (d.eval v) (w.eval v) (j.eval v) := by
  simp only [selectedTerm,Term.plus,Term.eval,Bin.eval,Term.times_value]
  rfl

def selectStageTemplate (w a flags d j : Term k) : Family k:=
  let p:=selectedTerm d w j
  .seq (maskTemplate w a (flags.plus j) (p.plus w))
    (joinTemplate w p (p.plus w) (selectedTerm d w (j.plus (.constant 1))))

theorem select_stage_template (w a flags d j : Term k) (v : Fin k→ℕ) :
    (selectStageTemplate w a flags d j).rows v=selectStage (w.eval v) (a.eval v) (flags.eval v) (d.eval v) (j.eval v) := by
  simp only [selectStageTemplate,Family.rows,mask_template,join_template,selected_term,Term.plus,Term.eval,Bin.eval]
  rfl

def selectTemplate (w count : Term k) (A : Term (k+1)) (flags d : Term k) : Family k:=
  .seq (zeroTemplate w d) (.each count (selectStageTemplate w.up A flags.up d.up (.var (Fin.last k))))

theorem select_template (w count : Term k) (A : Term (k+1)) (flags d : Term k) (v : Fin k→ℕ) :
    (selectTemplate w count A flags d).rows v=
      selectRows (w.eval v) (count.eval v) (fun j=>A.eval (extend v j)) (flags.eval v) (d.eval v) := by
  simp only [selectTemplate,Family.rows,zero_template,select_stage_template,Term.eval,Term.lifted,extend,Fin.lastCases_last]
  exact select_range ..

#print axioms select_template
end Paper7.NativeBinary
