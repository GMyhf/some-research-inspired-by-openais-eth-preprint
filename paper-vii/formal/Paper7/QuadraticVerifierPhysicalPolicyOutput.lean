import Paper7.QuadraticVerifierPhysicalPolicySheet

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open CircuitEncoding CircuitLanguages.Relativized NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid

def entry (xs : List Bool) (c : Fin g→Bool) (B t j : ℕ):Option Bool:=
  if cells xs c B t j 0 then some (cells xs c B t j 1) else none
theorem first_row (xs : List Bool) (c : Fin g→Bool) (B N : ℕ) (fit:xs.length≤N):
    (List.range N).filterMap (entry xs c B 0)=xs:=by
  apply emit_prefix _ _ _ fit
  · intro j hj;simp [entry,cells,hj]
  · intro j lo _;simp [entry,cells,Nat.not_lt.mpr lo]
theorem other_row (xs : List Bool) (c : Fin g→Bool) (B N i : ℕ) (fit:B≤N):
    (List.range N).filterMap (entry xs c B (i+1))=(if fbit c i then Code.field B i else []):=by
  cases selected:fbit c i with
  | false=>
    change (List.range N).filterMap _=[]
    apply List.filterMap_eq_nil_iff.mpr;intro j _
    by_cases h:j<B <;>simp [entry,cells,h,selected]
  | true=>
    change (List.range N).filterMap _=Code.field B i
    apply emit_prefix _ _ _ (by rwa [Code.field_length])
    · intro j hj;rw [Code.field_length] at hj;simp [entry,cells,hj,selected]
    · intro j lo _;rw [Code.field_length] at lo;simp [entry,cells,Nat.not_lt.mpr lo]

theorem sheets (xs : List Bool) (c : Fin g→Bool) (B N : ℕ) (fit:xs.length≤N) (bits:B≤N):
    (List.range (g+1)).flatMap (fun i=>(List.range N).filterMap (entry xs c B i))=xs++fields B (name c) (SelectedIndex.count c):=by
  rw [List.range_succ_eq_map,List.flatMap_cons,first_row _ _ _ _ fit,List.flatMap_map]
  congr 1
  calc
    _=(List.range g).flatMap (fun i=>if fbit c i then Code.field B i else []):=by apply List.flatMap_congr;intro i _;exact other_row xs c B N i bits
    _=_:=selections B c

theorem sheet_file (m : ℤ→Bool) (D N B : ℕ) (xs : List Bool) (c : Fin g→Bool)
    (fit:xs.length≤N) (bits:B≤N)
    (real:∀r<g+1,∀j<N,∀b<2,m (index D N 2 r j b)=cells xs c B r j b):
    textAt m D ((g+1)*N)=xs++fields B (name c) (SelectedIndex.count c):=by
  let idx:=fun i=>(D+i*2,D+i*2+1)
  have scan:=PairGrid.scanned m (List.range ((g+1)*N)) idx (item m D) (fun _ _=>rfl)
  have rect_:=PairGrid.rectangular m D (g+1) N (entry xs c B) (by
    intro t ht j hj;rw [real t ht j hj 0 (by decide),real t ht j hj 1 (by decide)];rfl)
  exact scan.symm.trans (rect_.trans (sheets xs c B N fit bits))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.sheet_file

