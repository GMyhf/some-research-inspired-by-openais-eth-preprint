import Paper7.CircuitLanguageCountSourceSpans
import Paper7.CircuitLanguageCountSpecialized

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Source
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter NativeBoolean ReductionLanguages
open NativeArithmeticFile.Transpose (alphabet)

def flatten (s : Symbol):=List.ofFn (alphabet.put (some s))
theorem encoded (xs : List Symbol):
    Fields.bits (FlattenedInput.encode (fun s=>alphabet.put (some s)) xs)=xs.flatMap flatten:=by
  unfold Fields.bits FlattenedInput.encode
  rw [List.ofFn_mul]
  have point (i : Fin xs.length) (h : Fin 7) :
      (let p:Fin xs.length×Fin 7:=finProdFinEquiv.symm ⟨i.val*7+h.val,by omega⟩;alphabet.put (some (xs.get p.1)) p.2)=alphabet.put (some (xs.get i)) h:=by
    have eq : (⟨i.val*7+h.val,by omega⟩ : Fin (xs.length*7))=finProdFinEquiv (i,h):=by
      apply Fin.ext;simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [eq,Equiv.symm_apply_apply]
  simp only [point]
  change (List.ofFn (fun i=>flatten (xs.get i))).flatten=_
  rw [List.ofFn_comp' xs.get flatten,List.ofFn_get]
  exact List.flatMap_def.symm

def tokens (g : Glyph) (m : ℤ→Bool) (N : ℕ):=(List.range N).map (fun i=>g.symbol (m (g.src i)))
theorem packet_data (g : Glyph) (m : ℤ→Bool) (i : ℕ):
    (packet g i).map (Cell.read m)=flatten (g.symbol (m (g.src i))):=by
  simp only [packet,List.map_map,List.finRange,flatten]
  rw [←List.ofFn_comp'];rfl
theorem span_data (g : Glyph) (m : ℤ→Bool) (N : ℕ):
    (cells g N).map (Cell.read m)=(tokens g m N).flatMap flatten:=by
  simp only [cells,List.map_flatMap,packet_data,tokens,List.flatMap_map]
def symbols (v : Fin k→ℕ) (m : ℤ→Bool) (rs : List (Term k×Glyph)):=rs.flatMap (fun h=>tokens h.2 m (h.1.eval v))
theorem reads (v : Fin k→ℕ) (m : ℤ→Bool) (rs : List (Term k×Glyph)):
    (allCells v rs).map (Cell.read m)=(symbols v m rs).flatMap flatten:=by simp only [allCells,symbols,List.map_flatMap,span_data,List.flatMap_assoc]

theorem fixed_tokens (s : Symbol) (m : ℤ→Bool) (N : ℕ):tokens (.fixed s) m N=List.replicate N s:=by
  simp [tokens,Glyph.symbol]
theorem raw_tokens (x : Input) (m : ℤ→Bool) (at_ : ∀j : Fin x.1,m j.val=x.2 j):
    tokens .data m x.1=(Fields.bits x).map Symbol.literal:=by
  apply List.ext_getElem
  · simp [tokens,Fields.bits]
  · intro i h other
    have fit:i<x.1:=by simpa only [tokens,List.length_map,List.length_range] using h
    simpa only [tokens,List.getElem_map,List.getElem_range,Glyph.symbol,Glyph.src,Fields.bits,List.getElem_ofFn] using congrArg Symbol.literal (at_ ⟨i,fit⟩)

def chunks (N M : Term k):List (Term k×Glyph):=
  [(M,.fixed .tick),((N.plus (.constant 1)).plus (N.plus M),.fixed .divider),(.constant 1,.fixed (.finish .mul)),
    (N,.fixed (.literal true)),(.constant 1,.fixed (.literal false)),(N,.data),(.constant 1,.fixed .blank)]

theorem input_spelling (N M : Term k) (v : Fin k→ℕ) (x : Input) (m : ℤ→Bool)
    (n : N.eval v=x.1) (data : ∀j : Fin x.1,m j.val=x.2 j):
    symbols v m (chunks N M)=QueryStream.sourceFile (parameters x (M.eval v)) (prefixBits x):=by
  simp only [symbols,chunks,List.flatMap_cons,List.flatMap_nil,fixed_tokens,n,Term.plus,Term.eval,Bin.eval,raw_tokens x m data]
  simp [QueryStream.sourceFile,parameters,prefixBits,Fields.bits,Fields.unary,List.replicate_succ,List.append_assoc,Nat.add_assoc,Nat.add_left_comm]

theorem source_bound (N M : Term k) (v : Fin k→ℕ) (c : Cell) (inside:c∈allCells v (chunks N M)):
    c.index<N.eval v+1:=by
  simp only [allCells,chunks,List.flatMap_cons,List.flatMap_nil,List.mem_append,List.not_mem_nil,or_false] at inside
  have one (g : Glyph) (a : ℕ) (h:c∈cells g a):∃j<a,c.index=g.src j:=by
    obtain ⟨j,hj,mem⟩:=List.mem_flatMap.mp h
    obtain ⟨bit,_,eq⟩:=List.mem_map.mp mem
    exact ⟨j,List.mem_range.mp hj,eq ▸ rfl⟩
  rcases inside with h|h|h|h|h|h|h
  all_goals obtain ⟨j,hj,eq⟩:=one _ _ h;rw [eq]
  all_goals first | exact Nat.succ_pos _ | exact hj.trans (Nat.lt_succ_self _)

end Paper7.CircuitLanguages.Preparation.CountCompiler.Source
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Source.input_spelling


