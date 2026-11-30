import Paper7.CircuitOracleWitnessRowTable
import Paper7.CircuitOracleCompactPairFile

namespace Paper7.CircuitLanguages.Relativized.WitnessPlan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter CompactWords CompactMemory
open Counter.MarkScan Gates

def maxRows (N : Term k):=(N.times (.constant 3)).plus (.constant 6)
def maxBits (N : Term k):=(N.times (.constant 8)).plus (.constant 18)
def slot_ (N : Term k):=cell N.up.up (QuerySegments.last k).up (QuerySegments.last (k+1))
def stencil (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (slot_ N).mask) (FormulaFootprint.lifted (slot_ N).data)
def family (N : Term k):Family k:=.seq (CompactMemory.program N) (PairGrid.paint (maxRows N) (maxBits N) (stencil N))
def output (N : Term k):=PairGrid.selection (maxRows N) (maxBits N) (stencil N)

theorem one (c : Circuit w) (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (t j : ℕ)
    (state:InputState c (N.eval v) m) (real_:N.eval v=3*(File.write c).length+w+1):
    (if (stencil N).value (env v t j 0) m then some ((stencil N).value (env v t j 1) m) else none)=
      ((rows c)[t]?).bind (fun row=>row[j]?):=by
  let V:=extend (extend v t) j
  have tag (i : ℕ):(column k).eval (env v t j i)=i:=(selections v t j i).2.2
  rw [stencil,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (slot_ N).mask).value (extend V 0) m then some ((FormulaFootprint.lifted (slot_ N).data).value (extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  have nv:N.up.up.eval V=N.eval v:=by simp only [V,Term.lifted]
  have z:=cell_value c N.up.up (QuerySegments.last k).up (QuerySegments.last (k+1)) V m (nv ▸ state) (nv.trans real_)
  simpa only [V,Term.lifted,QuerySegments.last_at] using z

theorem writes (c : Circuit w) (N : Term k) (v : Fin k→ℕ) (real_:N.eval v=3*(File.write c).length+w+1):
    Preparation.FamilyFile.result (family N) (output N) v (CompactWords.memory (entries c))=File.write (WitnessSearch.restricted c (fun _=>none)):=by
  let raw:=CompactWords.memory (entries c)
  let m:=Interpreter.rows 0 raw ((CompactMemory.program N).rows v)
  have size_:(entries c).length=(File.write c).length:=by rw [←original_bytes c,List.length_map]
  have bw:=Counter.CircuitPad.header_fits c
  have b:=prepared N v raw _ (raw_width c) (bw.trans (by omega))
  have state:InputState c (N.eval v) m:=⟨by omega,b⟩
  have r:(maxRows N).eval v=3*(N.eval v)+6:=by simp only [maxRows,Term.plus,Term.eval,Bin.eval,Term.times_value];omega
  have h:(maxBits N).eval v=8*(N.eval v)+18:=by simp only [maxBits,Term.plus,Term.eval,Bin.eval,Term.times_value];omega
  rw [←complete c]
  change Preparation.FamilyFile.result (.seq (CompactMemory.program N) _) _ v raw=_
  rw [output,PairGrid.file,r,h]
  change (List.range (3*N.eval v+6)).flatMap (fun t=>(List.range (8*N.eval v+18)).filterMap (fun j=>if (stencil N).value (env v t j 0) m then some ((stencil N).value (env v t j 1) m) else none))=_
  have cell_ (t j : ℕ): (if (stencil N).value (env v t j 0) m then some ((stencil N).value (env v t j 1) m) else none)=
      ((rows c)[t]?).bind (fun row=>row[j]?):=one c N v m t j state real_
  simp only [show (fun t=>(List.range (8*N.eval v+18)).filterMap (fun j=>if (stencil N).value (env v t j 0) m then some ((stencil N).value (env v t j 1) m) else none))=
    (fun t=>(List.range (8*N.eval v+18)).filterMap (fun j=>((rows c)[t]?).bind (fun row=>row[j]?))) from
      funext (fun t=>congrArg (List.range (8*N.eval v+18) |>.filterMap ·) (funext (cell_ t)))]
  exact WitnessRows.collect (rows c) _ _ (real_ ▸ row_length c) (fun s hs=>real_ ▸ byte_length c s hs)

theorem area (xs : List Word) (H : ℕ) (size_:∀s∈xs,s.length≤H):xs.flatten.length≤xs.length*H:=by
  induction xs with
  | nil=>simp
  | cons s xs ih=>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have lhs:=size_ s (List.mem_cons_self ..)
    have rhs:=ih (fun a ha=>size_ a (List.mem_cons_of_mem _ ha));omega

theorem expanded_size (c : Circuit w):let N:=3*(File.write c).length+w+1
    (File.write (WitnessSearch.restricted c (fun _=>none))).length≤(3*N+6)*(8*N+18):=by
  rw [←complete c]
  exact (area (rows c) _ (byte_length c)).trans (Nat.mul_le_mul_right _ (row_length c))

end Paper7.CircuitLanguages.Relativized.WitnessPlan
#print axioms Paper7.CircuitLanguages.Relativized.WitnessPlan.writes
