import Paper7.CircuitOracleWitnessFlags
import Paper7.CircuitOracleWitnessRowPlan
import Paper7.CircuitOracleWitnessTokenKernel

namespace Paper7.CircuitLanguages.Relativized.WitnessScript
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid WitnessFields QuerySegments Gates

def datum (i : Term k):Field k:=⟨.constant 2,fun j=>.branch j (.constant 0) (.fixed true) (.bit i)⟩
def flag (N i : Term k):Field k:=⟨.constant 1,fun _=>WitnessFlags.marker N i⟩
def layout (N : Term k):WitnessRows.Plan k:=WitnessRows.append (WitnessRows.many N datum)
  (WitnessRows.append (WitnessRows.one (lit [false])) (WitnessRows.many N (flag N)))
def part (q : Word) (c : Circuit w):List Word:=q.map (fun b=>[true,b])++
  ([ [false] ]++(List.range q.length).map (fun j=>[decide (WitnessFlags.IsFlag c j)]))
def mask (c : Circuit w) (n : ℕ):Word:=(List.range n).map (fun j=>decide (WitnessFlags.IsFlag c j))

theorem parts (q : Word) (c : Circuit w):(part q c).flatten=encode q (mask c q.length):=by
  simp only [part,List.flatten_append,←List.flatMap_def,List.flatten_cons,List.singleton_append,encode,mask,←List.map_eq_flatMap]

theorem datum_value (i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):Fits (datum i) v m [true,m (i.eval v)]:=by
  refine ⟨rfl,?_⟩;intro j hj
  have bound:j.eval v<2:=hj
  have cases_:j.eval v=0 ∨ j.eval v=1:=by omega
  rcases cases_ with h|h <;>simp only [datum,UniformTableau.branch_value,UniformTableau.bit_value,Term.eval,h] <;>rfl

theorem layout_value (e : ℕ→ℕ) (c : Circuit w) (s : Word) (N : Term k) (v : Fin k→ℕ)
    (size:N.eval v=(WitnessSearch.address e c s).length):
    let q:=WitnessSearch.address e c s
    WitnessRows.Fits (layout N) v (Streaming.sym false q) (part q c):=by
  let q:=WitnessSearch.address e c s
  let m:=Streaming.sym false q
  have left:WitnessRows.Fits (WitnessRows.many N datum) v m (q.map (fun b=>[true,b])):=by
    refine ⟨by simpa only [List.length_map] using size,?_⟩;intro i j hi
    have pos:i.eval v<q.length:=by simpa only [List.length_map] using hi
    rw [List.getElem_map]
    have bit:m (i.eval v)=q[i.eval v]:=by rw [show m (i.eval v)=_ from WitnessShape.digit q _,List.getElem?_eq_getElem pos];rfl
    exact WitnessRows.slot_value _ _ _ _ (bit ▸ datum_value i v m) j
  have right:WitnessRows.Fits (WitnessRows.many N (flag N)) v m ((List.range q.length).map (fun h=>[decide (WitnessFlags.IsFlag c h)])):=by
    refine ⟨by simpa only [List.length_map,List.length_range] using size,?_⟩;intro i j hi
    rw [List.getElem_map,List.getElem_range]
    apply WitnessRows.slot_value
    refine ⟨rfl,?_⟩;intro col hc
    have z:col.eval v=0:=by simpa only [List.length_singleton,Nat.lt_one_iff] using hc
    simp only [flag,z,List.getElem_cons_zero]
    exact WitnessFlags.marked e c s N i v size
  exact WitnessRows.appended left (WitnessRows.appended (WitnessRows.single _ _ _ _ (literal [false] v m)) right)

def height (N : Term k):=(N.times (.constant 2)).plus (.constant 1)
def sCell (N : Term k):=WitnessRows.closed (layout N.up.up) (last k).up (last (k+1))
def stencil (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (sCell N).mask) (FormulaFootprint.lifted (sCell N).data)
def family (N : Term k):Family k:=.seq .empty (PairGrid.paint (height N) (.constant 2) (stencil N))
def out (N : Term k):=PairGrid.selection (height N) (.constant 2) (stencil N)

theorem emitted (e : ℕ→ℕ) (c : Circuit w) (s : Word) (N : Term k) (v : Fin k→ℕ)
    (size:N.eval v=(WitnessSearch.address e c s).length):
    let q:=WitnessSearch.address e c s
    Preparation.FamilyFile.result (family N) (out N) v (Streaming.sym false q)=encode q (mask c q.length):=by
  let q:=WitnessSearch.address e c s
  let m:=Streaming.sym false q
  have row (r j : ℕ):(if (stencil N).value (env v r j 0) m then some ((stencil N).value (env v r j 1) m) else none)=
      ((part q c)[r]?).bind (fun xs=>xs[j]?):=by
    let V:=extend (extend v r) j
    have h (b : ℕ):(column k).eval (env v r j b)=b:=(selections v r j b).2.2
    rw [stencil,UniformTableau.branch_value,UniformTableau.branch_value,h,h]
    simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
    change (if (FormulaFootprint.lifted (sCell N).mask).value (extend V 0) m then some ((FormulaFootprint.lifted (sCell N).data).value (extend V 1) m) else none)=_
    rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
    have fit:=layout_value e c s N.up.up V (by simpa only [V,Term.lifted] using size)
    simpa only [sCell,V,Term.lifted,last_at] using WitnessRows.closed_value (layout N.up.up) (part q c) V m fit (last k).up (last (k+1))
  have heights:(height N).eval v=2*q.length+1:=by simp only [height,Term.plus,Term.eval,Bin.eval,Term.times_value,size,q];omega
  change Preparation.FamilyFile.result (family N) (out N) v m=_
  rw [family,out,PairGrid.file,heights,←parts]
  change (List.range (2*q.length+1)).flatMap (fun r=>(List.range 2).filterMap (fun j=>if (stencil N).value (env v r j 0) m then some ((stencil N).value (env v r j 1) m) else none))=_
  simp only [show (fun r=>(List.range 2).filterMap (fun j=>if (stencil N).value (env v r j 0) m then some ((stencil N).value (env v r j 1) m) else none))=
    (fun r=>(List.range 2).filterMap (fun j=>((part q c)[r]?).bind (fun xs=>xs[j]?))) from funext (fun r=>congrArg (List.range 2 |>.filterMap ·) (funext (row r)))]
  apply WitnessRows.collect
  · simp only [part,List.length_append,List.length_map,List.length_singleton,List.length_range];omega
  · intro xs hx
    simp only [part,List.mem_append,List.mem_map,List.mem_singleton] at hx
    rcases hx with ⟨b,_,rfl⟩|rfl|⟨i,_,rfl⟩ <;>simp

end Paper7.CircuitLanguages.Relativized.WitnessScript
#print axioms Paper7.CircuitLanguages.Relativized.WitnessScript.emitted
