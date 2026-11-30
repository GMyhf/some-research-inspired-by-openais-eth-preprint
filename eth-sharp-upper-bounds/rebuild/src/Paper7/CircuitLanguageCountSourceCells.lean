import Paper7.NativeBinaryMapTemplate
import Paper7.CircuitLanguageFamilyFileTransducer

/-! Consecutive physical Boolean row writes from earlier input cells,
with a separately retained true flag for every output position. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Source
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

structure Cell where
  index : ℕ
  value : Bool→Bool
def Cell.read (m : ℤ→Bool) (c : Cell):Bool:=c.value (m c.index)
def Cell.record (c : Cell) (d : ℕ):Row:=gate c.index c.index d (fun u _=>c.value u)
def install (d : ℕ):List Cell→List Row
  | []=>[]
  | c::cs=>c.record d::install (d+1) cs
theorem install_append (xs ys : List Cell) (d : ℕ):install d (xs++ys)=install d xs++install (d+xs.length) ys:=by
  induction xs generalizing d with
  | nil=>simp [install]
  | cons x xs ih=>simp only [List.cons_append,install,ih,List.length_cons,show d+1+xs.length=d+(xs.length+1) by omega]
theorem older (cs : List Cell) (d j : ℕ) (m : ℤ→Bool) (lt:j<d):
    rows 0 m (install d cs) j=m j:=by
  induction cs generalizing d m with
  | nil=>rfl
  | cons c cs ih=>
    change rows 0 (writeRow 0 m (c.record d)) (install (d+1) cs) j=_
    rw [ih _ _ (by omega),Cell.record,gate_value,if_neg (by omega)]
theorem evaluated (cs : List Cell) (d : ℕ) (m : ℤ→Bool) (below : ∀c∈cs,c.index<d):
    view (rows 0 m (install d cs)) d cs.length=cs.map (Cell.read m):=by
  induction cs generalizing d m with
  | nil=>rfl
  | cons c cs ih=>
    let M:=writeRow 0 m (c.record d)
    change view (rows 0 M (install (d+1) cs)) d (cs.length+1)=c.read m::cs.map (Cell.read m)
    rw [view,older _ _ _ _ (by omega),ih _ _ (fun p h=>(below p (.tail c h)).trans (Nat.lt_succ_self _))]
    congr 1
    · simp [M,Cell.record,gate_value,Cell.read]
    · apply List.map_congr_left
      intro p h
      have small:=below p (.tail c h)
      simp only [Cell.read,M,Cell.record,gate_value,if_neg (by omega : (p.index:ℤ)≠(d:ℤ))]
theorem selected (m : ℤ→Bool) (flag start N : ℕ) (yes:m flag=true):
    Guarded.fields m 0 ((List.range N).map (fun j=>(flag,start+j)))=view m start N:=by
  induction N generalizing start with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Guarded.fields,Nat.add_zero,Int.zero_add,yes,if_true,view]
    congr 1
    have eq:(fun j=>(flag,start+j.succ))=(fun j : ℕ=>(flag,start+1+j)):=by funext j;congr 1;omega
    simpa only [Function.comp_def,eq] using ih (start+1)

end Paper7.CircuitLanguages.Preparation.CountCompiler.Source
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Source.evaluated

