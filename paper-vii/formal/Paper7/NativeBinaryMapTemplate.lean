import Paper7.NativeBinaryMask
import Paper7.NativeBinaryAddTemplate

/-! Fixed loop templates for pointwise word operations. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem map_range (w : ℕ) (A B : ℕ→ℕ) (d : ℕ) (f : Bool→Bool→Bool) :
    (List.range w).map (fun i=>gate (A i) (B i) (d+i) f)=mapRows w A B d f := by
  induction w generalizing A B d with
  | zero=>rfl
  | succ w ih=>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,mapRows]
    simp only [Nat.add_zero]
    congr 1
    convert ih (fun i=>A (i+1)) (fun i=>B (i+1)) (d+1) using 1
    congr 1
    funext i
    simp [Nat.add_left_comm,Nat.add_comm]

def mapTemplate (w : Term k) (A B : Term (k+1)) (d : Term k) (f : Bool→Bool→Bool) : Family k:=
  .each w (gateTemplate A B (d.up.plus (.var (Fin.last k))) f)

theorem map_template (w : Term k) (A B : Term (k+1)) (d : Term k) (f : Bool→Bool→Bool) (v : Fin k→ℕ) :
    (mapTemplate w A B d f).rows v=
      mapRows (w.eval v) (fun i=>A.eval (extend v i)) (fun i=>B.eval (extend v i)) (d.eval v) f := by
  simp only [mapTemplate,Family.rows,gateTemplate,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  rw [←List.map_eq_flatMap]
  exact map_range ..

def zeroTemplate (w d : Term k) : Family k:=mapTemplate w (.constant 0) (.constant 0) d (fun _ _=>false)
def maskTemplate (w a b d : Term k) : Family k:=
  mapTemplate w (a.up.plus (.var (Fin.last k))) b.up d (· && ·)
def complementTemplate (w a d : Term k) : Family k:=
  mapTemplate w (a.up.plus (.var (Fin.last k))) (a.up.plus (.var (Fin.last k))) d (fun x _=>!x)

theorem zero_template (w d : Term k) (v : Fin k→ℕ) :
    (zeroTemplate w d).rows v=zeroRows (w.eval v) (d.eval v) := by
  rw [zeroTemplate,map_template]
  rfl

theorem mask_template (w a b d : Term k) (v : Fin k→ℕ) :
    (maskTemplate w a b d).rows v=maskRows (w.eval v) (a.eval v) (b.eval v) (d.eval v) := by
  simp only [maskTemplate,map_template,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  rfl

theorem complement_template (w a d : Term k) (v : Fin k→ℕ) :
    (complementTemplate w a d).rows v=complementRows (w.eval v) (a.eval v) (d.eval v) := by
  simp only [complementTemplate,map_template,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  rfl

#print axioms map_template
end Paper7.NativeBinary
