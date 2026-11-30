import Paper7.CircuitOracleQuerySegments

namespace Paper7.CircuitLanguages.Relativized.QuerySegments
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid

def Part.lift : Part d→Part (d+1)
  | .lit xs=>.lit xs | .fill b n=>.fill b n.up | .slice p n=>.slice p.up n.up

theorem lifted (v : Fin d→ℕ) (m : ℤ→Bool) (j : ℕ) (p : Part d):
    p.lift.word (extend v j) m=p.word v m:=by cases p <;>simp only [Part.lift,Part.word,Term.lifted,Fin.coe_cast]
theorem parts_lift (v : Fin d→ℕ) (m : ℤ→Bool) (j : ℕ) (ps : List (Part d)):
    (ps.map Part.lift).flatMap (Part.word (extend v j) m)=ps.flatMap (Part.word v m):=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp only [List.map_cons,List.flatMap_cons,lifted,ih]

def last (d : ℕ):Term (d+1):=.var (Fin.last d)
theorem last_at (v : Fin d→ℕ) (j : ℕ):(last d).eval (extend v j)=j:=by simp [last,Term.eval,extend]

def template (guard_ : Formula d) (ps : List (Part d)):Formula (d+2):=
  let n:=size (ps.map Part.lift)
  let i:=last d
  let open_:=Formula.binary (·&&·) (FormulaFootprint.lifted guard_) (before i n (.fixed true) (.fixed false))
  .branch (last (d+1)) (.constant 0) (FormulaFootprint.lifted open_) (FormulaFootprint.lifted (read (ps.map Part.lift) i))

theorem selected (g : Formula d) (ps : List (Part d)) (v : Fin d→ℕ) (m : ℤ→Bool) (j : ℕ):
    let f:=template g ps;let s:=ps.flatMap (Part.word v m)
    (if f.value (extend (extend v j) 0) m then some (f.value (extend (extend v j) 1) m) else none)=
     if g.value v m then s[j]? else none:=by
  let p:=ps.map Part.lift
  have len:(size p).eval (extend v j)=(ps.flatMap (Part.word v m)).length:=
    (length p _ m).symm.trans (congrArg List.length (parts_lift v m j ps))
  dsimp only
  simp only [template,UniformTableau.branch_value,last_at,Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false,
    FormulaFootprint.lift_value,Formula.binary_value,before_value,←show p=ps.map Part.lift from rfl,len,read_value,
    show p.flatMap (Part.word (extend v j) m)=ps.flatMap (Part.word v m) from parts_lift ..]
  cases g.value v m
  · rfl
  · by_cases inside:j<(ps.flatMap (Part.word v m)).length
    · rw [if_pos inside,List.getElem?_eq_getElem inside];rfl
    · rw [if_neg inside,List.getElem?_eq_none (by omega:j≥(ps.flatMap (Part.word v m)).length)];rfl

theorem emitted (R H : Term k) (g : Formula (k+1)) (ps : List (Part (k+1))) (v : Fin k→ℕ) (m : ℤ→Bool):
    let f:=template g ps
    Preparation.FamilyFile.result (.seq .empty (PairGrid.paint R H f)) (PairGrid.selection R H f) v m=
    (List.range (R.eval v)).flatMap (fun t=>(List.range (H.eval v)).filterMap (fun j=>
      if g.value (extend v t) m then (ps.flatMap (Part.word (extend v t) m))[j]? else none)):=by
  dsimp only
  rw [PairGrid.file]
  apply congrArg (List.flatMap · (List.range (R.eval v)))
  funext t
  apply congrArg (List.filterMap · (List.range (H.eval v)))
  funext j
  exact selected g ps (extend v t) m j

theorem filter_slots (xs : List α) (N : ℕ) (fit:xs.length≤N):(List.range N).filterMap (fun j=>xs[j]?)=xs:=by
  induction xs generalizing N with
  | nil=>simp
  | cons a xs ih=>
    cases N with
    | zero=>simp at fit
    | succ N=>
      rw [List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
      change a::(List.range N).filterMap (fun j=>xs[j]?)=a::xs
      rw [ih N (by simp at fit;exact fit)]

theorem one_row (f : ℕ→List α) (i R : ℕ) (lt:i<R) (rest:∀j<R,j≠i→f j=[]):(List.range R).flatMap f=f i:=by
  induction R with
  | zero=>omega
  | succ R ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases end_:R=i
    · have old:(List.range R).flatMap f=[]:=List.flatMap_eq_nil_iff.mpr (fun j hj=>rest j (by have:=List.mem_range.mp hj;omega) (by have:=List.mem_range.mp hj;omega))
      rw [old,end_,List.nil_append]
    · rw [rest R (by omega) end_,List.append_nil];exact ih (by omega) (fun j hj=>rest j (by omega))

end Paper7.CircuitLanguages.Relativized.QuerySegments
#print axioms Paper7.CircuitLanguages.Relativized.QuerySegments.emitted


