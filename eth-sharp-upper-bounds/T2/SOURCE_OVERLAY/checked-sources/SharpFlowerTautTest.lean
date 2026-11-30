import SharpFlowerOptimalNormalize

namespace ETHSharpOuter.SparseDfs.Flower.TautTest
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream Paper7.PermissionBareRecordRelation Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open Paper7.CircuitLanguages Paper7.ReductionLanguages Paper7.MainSparse
open ETHSharpOuter.SparseDfs.Flower

def input (x : UnitsRequest) : Word := pair (tally x.vars) x.input
def bad (x : UnitsRequest) : Prop := ∃ i : Fin x.vars, evenLit i∈x.H ∧ oddLit i∈x.H
instance (x : UnitsRequest) : Decidable (bad x) := by unfold bad; infer_instance

theorem exact_source_taut (x : UnitsRequest) :
    bad x ↔ taut (transportClause (actualLitEquiv x.vars) x.H) := by
  have mem (l : Lit (Fin x.vars)) :
      l∈transportClause (actualLitEquiv x.vars) x.H ↔ actualSlot l∈x.H := by
    change l∈x.H.map (actualLitEquiv x.vars).toEmbedding ↔ (actualLitEquiv x.vars).symm l∈x.H
    simp
  constructor
  · rintro ⟨i,a,b⟩
    refine ⟨(i,true),(mem _).mpr a,(mem _).mpr ?_⟩
    exact b
  · rintro ⟨⟨i,b⟩,first,second⟩
    have hi := (mem _).mp first
    have hj := (mem _).mp second
    cases b
    · exact ⟨i,hj,hi⟩
    · exact ⟨i,hi,hj⟩

private def marks (x : UnitsRequest) : Word :=
  (List.finRange x.vars).flatMap (fun i=>if evenLit i∈x.H ∧ oddLit i∈x.H then [true] else [])

private theorem marks_nil (x : UnitsRequest) : marks x=[] ↔ ¬bad x := by
  have aux (l : List (Fin x.vars)) :
      (l.flatMap (fun i=>if evenLit i∈x.H ∧ oddLit i∈x.H then [true] else []))=[] ↔
        ∀ i∈l, ¬(evenLit i∈x.H ∧ oddLit i∈x.H) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases h : evenLit i∈x.H ∧ oddLit i∈x.H
      · constructor
        · intro impossible
          simp [List.flatMap_cons,h] at impossible
        · intro all_
          exact (all_ i (by simp) h).elim
      · rw [List.flatMap_cons,if_neg h,List.nil_append,ih]
        constructor
        · intro all_ j in_
          rcases List.mem_cons.mp in_ with same|tail
          · exact same.symm ▸ h
          · exact all_ j tail
        · intro all_ j in_
          exact all_ j (List.mem_cons_of_mem _ in_)
  unfold marks bad
  rw [aux]
  simp

private def nterm : Term 1 := .var 0
private def cap : Term 1 := ((Term.var 0).plus (.var 0)).plus (.constant 1)
private def eIdx : Term 2 := index.plus index
private def oIdx : Term 2 := eIdx.plus (.constant 1)
private def plan : Plan 1 :=
  times nterm (.guard_ (.read eIdx) (.guard_ (.read oIdx) (literal [true])))

private theorem marks_value (x : UnitsRequest) :
    text_ (2*x.vars+1) (memory x.input) (2*x.vars+1) plan (fun _ : Fin 1=>x.vars)=marks x := by
  let v := fun _ : Fin 1=>x.vars
  let s := 2*x.vars+1
  let m := memory x.input
  have point (i : ℕ) (hi : i<x.vars) :
      text_ s m s (.guard_ (.read eIdx) (.guard_ (.read oIdx) (literal [true]))) (extend v i) =
        (if evenLit ⟨i,hi⟩∈x.H ∧ oddLit ⟨i,hi⟩∈x.H then [true] else []) := by
    have ev : eIdx.eval (extend v i)=(evenLit (n:=x.vars) ⟨i,hi⟩).val := by
      simp [eIdx,evenLit,Term.plus,Term.eval,Bin.eval,index_value]
    have od : oIdx.eval (extend v i)=(oddLit (n:=x.vars) ⟨i,hi⟩).val := by
      simp [oIdx,eIdx,oddLit,Term.plus,Term.eval,Bin.eval,index_value]
    have read (j : Fin (2*x.vars)) : m j.val=decide (j∈x.H) := by
      rw [show m=memory x.input from rfl,memory_at x.input ⟨j.val,by simp [UnitsRequest.input,bits]⟩]
      simp [UnitsRequest.input,bits]
    have test (p : Term 2) (j : Fin (2*x.vars)) (e : p.eval (extend v i)=j.val) :
        (Rel.read p).holds (extend v i) m s ↔ j∈x.H := by
      rw [Rel.holds,e,read]
      simp only [decide_eq_true_eq,true_and,show j.val<s from j.isLt.trans (Nat.lt_succ_self _)]
    rw [text_,text_,literal_]
    by_cases a : evenLit (n:=x.vars) ⟨i,hi⟩∈x.H <;>
      by_cases b : oddLit (n:=x.vars) ⟨i,hi⟩∈x.H <;>
      simp [test _ _ ev,test _ _ od,a,b]
  rw [plan,repeat_ _ _ _ _ _ _ (show nterm.eval v≤s from by change x.vars≤2*x.vars+1;omega)]
  have ranks : (List.finRange x.vars).map Fin.val=List.range x.vars := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp
  rw [show nterm.eval v=x.vars from rfl,←ranks,List.flatMap_map,marks]
  apply List.flatMap_congr
  intro j _
  exact point j.val j.isLt

private theorem actual_marks : Prints input marks := by
  let v := fun x : UnitsRequest=>fun _ : Fin 1=>x.vars
  have f : Prints input (fun x=>tally x.vars) := fst_ _ _
  have g : Prints input UnitsRequest.input := snd_ _ _
  have req := Files.frame input (by decide : 1≤252) v UnitsRequest.input (fun _=>f) g
  obtain ⟨Z,o,p,A,e,clock,run_⟩ := physical (by decide : 1≤252) (.empty : Family 1) plan cap cap
  apply req.raw clock
  intro x
  have h := run_ (v x) x.input (show 0<cap.eval (v x) by change 0<x.vars+x.vars+1;omega)
  apply h.trans
  simp only [Family.rows,rows]
  simpa [v,cap,Term.plus,Term.eval,Bin.eval,Nat.two_mul] using marks_value x

/-- Real two-read test on every adjacent literal pair with true iff there
is a tautological pair. It is a polynomial ordinary printer. -/
theorem actual : Prints input (fun x=>[decide (bad x)]) := by
  apply (actual_marks.ifEmpty (constant input [false]) (constant input [true])).congr
  intro x
  by_cases h:bad x <;> simp [List.length_eq_zero_iff,marks_nil,h]

#print axioms exact_source_taut
#print axioms actual
end ETHSharpOuter.SparseDfs.Flower.TautTest

