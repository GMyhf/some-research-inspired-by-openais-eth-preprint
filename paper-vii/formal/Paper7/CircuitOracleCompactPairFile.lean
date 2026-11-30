import Paper7.CircuitOracleCompactPairGrid
import Paper7.WordMultiTapeOutputPairFiles

namespace Paper7.CircuitLanguages.Relativized.PairGrid
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter Flat Preparation.FamilyFile

theorem pairs (R H : Term k) (F : Formula (k+3)) (v : Fin k→ℕ):
    (selection R H F).pairs v=(List.range (R.eval v*H.eval v)).map (fun i=>((base R H F).eval v+i*2,(base R H F).eval v+i*2+1)):=by
  simp only [selection,Selection.pairs,cell,Term.times_value,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,Nat.add_zero]
theorem scanned (M : ℤ→Bool) (xs : List ℕ) (p : ℕ→ℕ×ℕ) (f : ℕ→Option Bool)
    (each:∀i∈xs,(if M (p i).1 then some (M (p i).2) else none)=f i):
    Guarded.fields M 0 (xs.map p)=xs.filterMap f:=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    have value:=each i (List.mem_cons_self ..)
    have rest:=ih (fun x hx=>each x (List.mem_cons_of_mem i hx))
    simp only [List.map_cons,Guarded.fields,Int.zero_add,List.filterMap_cons,←value,rest]
    cases M (p i).1 <;>rfl

theorem rectangular (M : ℤ→Bool) (b R H : ℕ) (f : ℕ→ℕ→Option Bool)
    (ok:∀t<R,∀h<H,(if M (index b H 2 t h 0) then some (M (index b H 2 t h 1)) else none)=f t h):
    Guarded.fields M 0 ((List.range (R*H)).map (fun i=>(b+i*2,b+i*2+1)))=
      (List.range R).flatMap (fun t=>(List.range H).filterMap (f t)):=by
  induction R with
  | zero=>simp only [Nat.zero_mul,List.range_zero,List.map_nil,Guarded.fields,List.flatMap_nil]
  | succ r ih=>
    rw [Nat.succ_mul,List.range_add,List.map_append,OutputPairs.fields_append,List.map_map,
      ih (fun t ht=>ok t (by omega)),List.range_succ,List.flatMap_append,List.flatMap_singleton]
    congr 1
    apply scanned
    intro i hi
    have value:=ok r (Nat.lt_succ_self r) i (List.mem_range.mp hi)
    simpa only [Function.comp_apply,Prod.fst,Prod.snd,index,Nat.add_zero,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using value

theorem file (prior : Family k) (R H : Term k) (F : Formula (k+3)) (v : Fin k→ℕ) (raw : ℤ→Bool):
    let old:=rows 0 raw (prior.rows v)
    result (.seq prior (paint R H F)) (selection R H F) v raw=(List.range (R.eval v)).flatMap (fun t=>
      (List.range (H.eval v)).filterMap (fun h=>if F.value (env v t h 0) old then some (F.value (env v t h 1) old) else none)):=by
  dsimp only
  let old:=rows 0 raw (prior.rows v)
  let M:=rows 0 old ((paint R H F).rows v)
  have read_:=actual R H F v old
  simp only [Preparation.FamilyFile.result,Family.rows,rows_append,pairs]
  apply rectangular
  intro t ht h hh
  change (if M _ then some (M _) else none)=_
  rw [show M _=_ from read_ t ht h hh 0 (by decide),show M _=_ from read_ t ht h hh 1 (by decide)]

end Paper7.CircuitLanguages.Relativized.PairGrid
#print axioms Paper7.CircuitLanguages.Relativized.PairGrid.file


