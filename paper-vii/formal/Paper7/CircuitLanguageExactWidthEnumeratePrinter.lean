import Paper7.CircuitLanguageExactWidthEnumerateRows
import Paper7.CircuitLanguageExactWidthNamedPrinter

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open ReductionLanguages Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactOutput CompactMemory QuerySegments Cuboid

def columns (N : Term k):=(N.plus (.constant 2)).times (.constant 8)
def scanCell (N : Term k):=cell_ N.up.up (last k).up (last (k+1))
def blueprint (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (scanCell N).mask) (FormulaFootprint.lifted (scanCell N).data)
def layout (N : Term k):Family k:=.seq (CompactMemory.program N) (PairGrid.paint N (columns N) (blueprint N))
def outputs (N : Term k):=PairGrid.selection N (columns N) (blueprint N)

theorem index_read (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (u : ℕ) (tail : Word) {b : ℕ}
    (len:N.eval v=(source u (Fields.unary u++tail)).length) (H:Ready (NativeBinary.memory (source u (Fields.unary u++tail))) m (N.eval v) b) (r j : ℕ):
    let z:=Fields.unary u++tail;let files:=(questions z u).map Scratch.Map.record
    (if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none)=
      (files[r]?).bind (fun a=>a[j]?):=by
  let V:=extend (extend v r) j
  have tag (h : ℕ):(column k).eval (env v r j h)=h:=(selections v r j h).2.2
  rw [blueprint,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (scanCell N).mask).value (extend V 0) m then some ((FormulaFootprint.lifted (scanCell N).data).value (extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  have bits:=authored_cell N.up.up (last k).up (last (k+1)) V m u tail
    (by simpa only [V,Term.lifted] using len) (by simpa only [V,Term.lifted] using H)
  change (scanCell N).see V m=_
  rw [show (scanCell N).see V m=_ from bits]
  simp only [V,Term.lifted,last_at,questions,List.getElem?_map]
  by_cases active:r<2^u
  · rw [if_pos active,List.getElem?_range active];rfl
  · have missing:(List.range (2^u))[r]?=none:=List.getElem?_eq_none (by rw [List.length_range];omega)
    rw [if_neg active,missing];rfl

theorem files_generated (N : Term k) (v : Fin k→ℕ) (u : ℕ) (tail : Word)
    (sz:N.eval v=(source u (Fields.unary u++tail)).length):
    let z:=Fields.unary u++tail;let raw:=NativeBinary.memory (source u z)
    FamilyFile.result (layout N) (outputs N) v raw=Scratch.Map.records (questions z u):=by
  let z:=Fields.unary u++tail
  let ss:=source u z
  let m:=Interpreter.rows 0 (NativeBinary.memory ss) ((CompactMemory.program N).rows v)
  let xs:=(questions z u).map Scratch.Map.record
  have lengths:N.eval v=2*(2^u)+1+z.length:=by rw [sz,source_parts,List.length_append,prefix_size]
  have us:u≤z.length:=by simp [z,Fields.unary]
  obtain ⟨b,H⟩:=source_ready ss N v sz
  change FamilyFile.result (.seq (CompactMemory.program N) _) _ v (NativeBinary.memory ss)=xs.flatten
  rw [outputs,PairGrid.file]
  have row_eq (r : ℕ):(List.range ((columns N).eval v)).filterMap (fun j=>if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none)=
      (List.range ((columns N).eval v)).filterMap (fun j=>(xs[r]?).bind (fun a=>a[j]?)):=congrArg ((List.range ((columns N).eval v)).filterMap ·) (funext (index_read N v m u tail sz H r))
  change (List.range (N.eval v)).flatMap (fun r=>(List.range ((columns N).eval v)).filterMap (fun j=>if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none))=_
  simp only [row_eq]
  apply WitnessRows.collect
  · simp only [xs,questions,List.length_map,List.length_range];omega
  · intro row hit
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hit
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hq
    simp only [Scratch.Map.record,List.length_append,Scratch.Map.pairs_size,List.length_singleton,query,Counter.Tagged.pairWord,
      Fields.unary,List.length_replicate,CircuitEncoding.Code.field_length,columns,Term.times_value,Term.plus,Term.eval,Bin.eval]
    omega

def N:Term 1:=.var 0

theorem printer:∃P : Decider,∃o : Fin P.k,∃K d : ℕ,∀u tail,
    let z:=Fields.unary u++tail;let x:=Fields.word (source u z)
    Decoder.At P o x (Fields.word (Scratch.Map.records (questions z u))) (K*(x.1+1)^d):=by
  let src:=fun a : ℕ×Word=>Fields.word (source a.1 (Fields.unary a.1++a.2))
  let dst:=fun a : ℕ×Word=>Scratch.Map.records (questions (Fields.unary a.1++a.2) a.1)
  have correct (a : ℕ×Word) (_:True):FamilyFile.original (layout N) (outputs N) (src a)=dst a:=by
    change FamilyFile.result (layout N) (outputs N) (fun _=>(src a).1) (Streaming.sym false (Fields.bits (Fields.word _)))=_
    rw [Fields.bits_word]
    exact files_generated N (fun _=>(src a).1) a.1 a.2 rfl
  obtain ⟨P,o,K,d,run_⟩:=ExactWidth.Named.whole_file (layout N) (outputs N) src dst (fun _=>True) correct
  exact ⟨P,o,K,d,fun u tail=>run_ (u,tail) trivial⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.printer

