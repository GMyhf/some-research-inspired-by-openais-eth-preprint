import Paper7.NativeBinaryMemory
import Paper7.CircuitLanguageFamilyFileTransducer
import Paper7.NativeBinaryAddTemplate

/-! Export a whole computed address interval from a standard bare binary
input. A zero output cell is occupied, and the final head returns to zero. -/
namespace Paper7.NativeFamilyWindowFile
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def writer (F:Family 1) (K:Term 1):Family 1:=
  .seq F (gateTemplate K K K (fun _ _=>true))
def ports (K:Term 1):FamilyFile.Selection 1:=⟨K,K.up,.var (Fin.last 1)⟩
def cells (m:ℤ→Bool) (n:ℕ):=(List.range n).map (fun j:ℕ=>m j)

theorem extract (xs:List ℕ) (m:ℤ→Bool) (a:ℕ) (on_:m a=true):
    Guarded.fields m 0 (xs.map (fun j=>(a,j)))=xs.map (fun j:ℕ=>m j):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,Guarded.fields,Int.zero_add,on_,if_true,ih]

theorem all_bits (F:Family 1) (K:Term 1) (v:Fin 1→ℕ) (m:ℤ→Bool):
    FamilyFile.result (writer F K) (ports K) v m=cells (rows 0 m (F.rows v)) (K.eval v):=by
  let o:=rows 0 m (F.rows v);let k:=K.eval v
  let after_:=writeRow 0 o (gate k k k (fun _ _=>true))
  have on_:after_ k=true:=by simp [after_,gate_value]
  have ps:(ports K).pairs v=(List.range k).map (fun j=>(k,j)):=by
    simp only [ports,FamilyFile.Selection.pairs,Term.lifted,Term.eval,extend,Fin.lastCases_last];rfl
  rw [FamilyFile.result,ps]
  change Guarded.fields (rows 0 m (F.rows v++[gate k k k (fun _ _=>true)])) 0 _=_
  rw [rows_append];change Guarded.fields after_ 0 _=_
  rw [extract _ _ _ on_];apply List.map_congr_left;intro j hj
  exact other_write o _ j (Nat.ne_of_lt (List.mem_range.mp hj))

def returned (F:Family 1) (K:Term 1) (x:Input):=
  Fields.word (FamilyFile.original (writer F K) (ports K) x)
theorem ordinary (F:Family 1) (K:Term 1):∃C e:ℕ,PrintsWithin (FamilyFile.transducer (writer F K) (ports K))
    (FamilyFile.output (writer F K) (ports K)) (returned F K) (fun n=>C*(n+1)^e):=FamilyFile.files .. 
theorem bytes (F:Family 1) (K:Term 1) (xs:List Bool):
    Fields.bits (returned F K (Fields.word xs))=
    cells (rows 0 (memory xs) (F.rows (fun _=>xs.length))) (K.eval (fun _=>xs.length)):=by
  rw [returned,Fields.bits_word,FamilyFile.original,Fields.bits_word]
  exact all_bits .. 

end Paper7.NativeFamilyWindowFile
#print axioms Paper7.NativeFamilyWindowFile.ordinary
