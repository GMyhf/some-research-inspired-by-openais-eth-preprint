import Paper7.CircuitOracleCompactOriginalSlots
import Paper7.CircuitOracleCompactPairFile
import Paper7.CircuitOracleCompactLift

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter CompactWords CompactMemory
open PermissionUniversalPascal Gates Counter.MarkScan

def countRows (N : Term k):=N.plus (.constant 4)
def slot (N : Term k):Slot (k+2):=originalSlot N.up.up (index_ k).up (index_ (k+1))
def formula (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (slot N).mask) (FormulaFootprint.lifted (slot N).data)
def family (N : Term k):Family k:=.seq (CompactMemory.program N) (PairGrid.paint (countRows N) (width N) (formula N))
def output (N : Term k):=PairGrid.selection (countRows N) (width N) (formula N)
def words (R H : ℕ) (f : ℕ→ℕ→Option Bool):=(List.range R).flatMap (fun t=>(List.range H).filterMap (f t))

theorem one (c : Circuit w) (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (t h : ℕ)
    (S:InputState c (N.eval v) m) (realSize:N.eval v=3*(entries c).length):
    (if (formula N).value (env v t h 0) m then some ((formula N).value (env v t h 1) m) else none)=
      record c (bits (N.eval v)) t h:=by
  let V:=extend (extend v t) h
  have tag (j : ℕ):(column k).eval (env v t h j)=j:=(selections v t h j).2.2
  rw [formula,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (slot N).mask).value (extend V 0) m then some ((FormulaFootprint.lifted (slot N).data).value (extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  change (originalSlot N.up.up (index_ k).up (index_ (k+1))).see V m=_
  have nv:N.up.up.eval V=N.eval v:=by simp only [V,Term.lifted]
  rw [original_value c N.up.up (index_ k).up (index_ (k+1)) V m (nv ▸ S) (nv.trans realSize),nv]
  congr 1
  · rw [Term.lifted];simp [index_,Term.eval,extend]
  · simp [V,index_,Term.eval,extend]

theorem series (c : Circuit w) (N : Term k) (v : Fin k→ℕ) (realSize:N.eval v=3*(entries c).length):
    Preparation.FamilyFile.result (family N) (output N) v (memory (entries c))=
      words (N.eval v+4) (bits (N.eval v)) (record c (bits (N.eval v))):=by
  let raw:=memory (entries c)
  let pre:=rows 0 raw ((CompactMemory.program N).rows v)
  have le:(entries c).length≤N.eval v:=by rw [realSize];omega
  have bw:CircuitEncoding.Code.width w c.gates≤N.eval v:=by
    have sz:(entries c).length=(File.write c).length:=by rw [←original_bytes c,List.length_map]
    exact (Counter.CircuitPad.header_fits c).trans (sz ▸ le)
  have S:InputState c (N.eval v) pre:=⟨le,prepared N v raw _ (raw_width c) bw⟩
  have msg:=PairGrid.file (CompactMemory.program N) (countRows N) (width N) (formula N) v raw
  change Preparation.FamilyFile.result (family N) (output N) v raw=_
  rw [show Preparation.FamilyFile.result (family N) (output N) v raw=_ from msg,(layout N v).2.2.2.1]
  change (List.range (N.eval v+4)).flatMap _=_
  have per (t : ℕ): (List.range (bits (N.eval v))).filterMap (fun h=>if (formula N).value (env v t h 0) pre then some ((formula N).value (env v t h 1) pre) else none)=
      (List.range (bits (N.eval v))).filterMap (record c (bits (N.eval v)) t):=congrArg (fun f=>(List.range (bits (N.eval v))).filterMap f) (funext (fun h=>one c N v pre t h S realSize))
  exact congrArg (fun f=>(List.range (N.eval v+4)).flatMap f) (funext per)

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.series


