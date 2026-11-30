import Paper7.NativeFamilyTableauInput
import Paper7.WordMultiTapeGeneralProgram

/-! The initial formula schedule has exactly the actual machine seed.
This discharges all initial-state hypotheses of the general tableau. -/
namespace Paper7.WordSimulation.MultiTape.FamilyTableau
open CounterCode.Stmt.Emitter BooleanTree UniformTableau NativeBinary

def controlSize {q r B : ℕ} (_M : Machine q r B):=q

def registers (F : Family k) {d : ℕ}:=fun r=>(Formula.fixed ((F.boot (fun _=>0) (fun _=>false)).register r):Formula d)

def cells (F : Family k) (params : Fin k→Term d) (n T : Term d):=
  lane F (fun j=>(params j).up) n.up T.up (.var (Fin.last d))

theorem transported_lane (F : Family k) (params : Fin k→Term d) (n T pos : Term d) (v : Fin d→ℕ)
    (nn : ℕ) (nv : n.eval v=nn) (W : ℕ) (i : Fin W) (at_ : pos.eval v=i.val)
    (l : Lane (k+F.recordPrinter.scratch+5) 8) (bits : Fin nn→Bool)
    (m : ℤ→Bool) (raw : ∀j,m (j.val:ℕ)=bits j) :
    (lane F params n T pos l).value v m=
      pin (-(T.eval v:ℤ)) (F.boot (fun j=>(params j).eval v) (memory (List.ofFn bits))) (.inr (l,i)):=by
  subst nn
  exact lane_value F params n T pos v W i at_ l bits m raw

theorem checked_input (F : Family k) (params : Fin k→Term d) (n L T : Term d) (v : Fin d→ℕ)
    (bound : ∀j,(params j).eval v≤L.eval v) (fits : n.eval v≤L.eval v)
    (bits : Fin (n.eval v)→Bool) :
    let S:=initial (F.start (fun j=>(params j).eval v) [] (n.eval v) (L.eval v)) bits
    ∀a∈(columns _ _ 8 n (window L T) (registers F) (cells F params n T)).tasks v,
      correctAt (model F.machine S (-(T.eval v:ℤ)) bits ((window L T).eval v)) a:=by
  let W:=window L T
  let S:=initial (F.start (fun j=>(params j).eval v) [] (n.eval v) (L.eval v)) bits
  let m:=model F.machine S (-(T.eval v:ℤ)) bits (W.eval v)
  have seed : S=F.boot (fun j=>(params j).eval v) (memory (List.ofFn bits)):=by
    simpa only [List.nil_append,List.length_nil,Nat.zero_add] using
      F.start_value (fun j=>(params j).eval v) [] (n.eval v) (L.eval v) bound (by simpa only [List.length_nil,Nat.zero_add] using fits) bits
  have source (i : Fin (n.eval v)) : m i.val=bits i:=indexed F.machine S _ bits (W.eval v) (.inl i)
  apply column_tasks
  · intro i
    have tar:=col_model F.machine S (-(T.eval v:ℤ)) bits (W.eval v) 0 (.inl i)
    simp only [reg_loc,rowBase,Nat.zero_mul,Nat.add_zero,MultiTape.run] at tar
    exact ⟨trivial,tar.symm⟩
  · intro l i
    let ev:=extend v i.val
    have index : (Term.var (Fin.last d)).eval ev=i.val:=by simp [ev,Term.eval,extend]
    have nn : n.up.eval ev=n.eval v:=Term.lifted ..
    have tt : T.up.eval ev=T.eval v:=Term.lifted ..
    have pp : (fun j=>(params j).up.eval ev)=fun j=>(params j).eval v:=by funext j;exact Term.lifted ..
    have value:=transported_lane F (fun j=>(params j).up) n.up T.up _ ev (n.eval v) nn
      (W.eval v) i index l bits m source
    rw [tt,pp,←seed] at value
    have safe:=lane_safe F (fun j=>(params j).up) n.up T.up (.var (Fin.last d)) ev l
    rw [nn] at safe
    have tar:=col_model F.machine S (-(T.eval v:ℤ)) bits (W.eval v) 0 (.inr (l,i))
    simp only [lane_loc,rowBase,Nat.zero_mul,Nat.add_zero,MultiTape.run] at tar
    have low : n.eval v≤laneLoc (controlSize F.machine) (n.eval v) (W.eval v) l i.val:=Nat.le_add_right ..
    exact ⟨Expr.increase _ low safe,value.trans tar.symm⟩

#print axioms checked_input
end Paper7.WordSimulation.MultiTape.FamilyTableau
