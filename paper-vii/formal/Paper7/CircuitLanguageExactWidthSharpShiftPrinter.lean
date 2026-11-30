import Paper7.CircuitLanguageExactWidthSharpShiftRows

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
open Relativized CircuitEncoding WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactMemory CompactOutput GateCNF QuerySegments Cuboid ReductionLanguages

def scanning (N : Term k):=pickBlobs N.up.up (last (k+1))
def blueprint (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (scanning N).mask) (FormulaFootprint.lifted (scanning N).data)
def writeRows (N : Term k):Family k:=.seq (CompactMemory.program N) (PairGrid.paint (.constant 1) (N.plus (.constant 1)) (blueprint N))
def takeRows (N : Term k):=PairGrid.selection (.constant 1) (N.plus (.constant 1)) (blueprint N)

theorem stencil (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {q : ℕ} (w u n : ℕ) (a b : Word)
    (H:Ready (NativeBinary.memory (packet w u n a b)) m (packet w u n a b).length q) (sz:N.eval v=(packet w u n a b).length) (r j : ℕ):
    (if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none)=(payload w u n)[j]?:=by
  let V:=extend (extend v r) j
  have tag (h : ℕ):(column k).eval (env v r j h)=h:=(selections v r j h).2.2
  rw [blueprint,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (scanning N).mask).value (extend V 0) m then some ((FormulaFootprint.lifted (scanning N).data).value (extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  change (scanning N).see V m=_
  simpa only [V,Term.lifted,last_at] using viewBlobs N.up.up (last (k+1)) V m w u n a b H (by simpa only [V,Term.lifted] using sz)

theorem bytes (N : Term k) (v : Fin k→ℕ) (w u n : ℕ) (a b : Word) (sz:N.eval v=(packet w u n a b).length) (le:u≤w) (cap:n≤2^u):
    FamilyFile.result (writeRows N) (takeRows N) v (NativeBinary.memory (packet w u n a b))=Code.field (w+1) (n*2^(w-u)):=by
  let xs:=packet w u n a b
  let m:=Interpreter.rows 0 (NativeBinary.memory xs) ((CompactMemory.program N).rows v)
  obtain ⟨q,H⟩:=Exhaust.source_ready xs N v sz
  change FamilyFile.result (.seq (CompactMemory.program N) _) _ v (NativeBinary.memory xs)=_
  rw [takeRows,PairGrid.file]
  let C:=N.eval v+1
  change (List.range 1).flatMap (fun r=>(List.range C).filterMap (fun j=>if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none))=_
  rw [show List.range 1=[0] from rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have same:=congrArg ((List.range C).filterMap ·) (funext (stencil N v m w u n a b (sz ▸ H) sz 0))
  apply same.trans
  rw [restored w u n le cap]
  apply filter_slots
  rw [Code.field_length];change w+1≤N.eval v+1
  exact Nat.add_le_add_right (sz ▸ header_bound (locations w u n a b).2.2.1) 1

structure Data where
  w : ℕ
  u : ℕ
  n : ℕ
  compact : Word
  original : Word

theorem printed:∃M : Decider,∃o : Fin M.k,∃K d : ℕ,∀w u n : ℕ,∀a b : Word,u≤w→n≤2^u→let x:=packet w u n a b
    Decoder.At M o (Fields.word x) (Fields.word (Code.field (w+1) (n*2^(w-u)))) (K*(x.length+1)^d):=by
  let N:Term 1:=.var 0
  let src:=fun t : Data=>Fields.word (packet t.w t.u t.n t.compact t.original)
  let dst:=fun t : Data=>Code.field (t.w+1) (t.n*2^(t.w-t.u))
  let P:=fun t : Data=>t.u≤t.w ∧ t.n≤2^t.u
  have correct (t : Data) (h:P t):FamilyFile.original (writeRows N) (takeRows N) (src t)=dst t:=by
    change FamilyFile.result (writeRows N) (takeRows N) (fun _=>(src t).1) (Streaming.sym false (Fields.bits (Fields.word _)))=_
    rw [Fields.bits_word];exact bytes N (fun _=>(src t).1) t.w t.u t.n t.compact t.original rfl h.1 h.2
  obtain ⟨M,o,K,d,run_⟩:=ExactWidth.Named.whole_file (writeRows N) (takeRows N) src dst P correct
  exact ⟨M,o,K,d,fun w u n a b h l=>run_ ⟨w,u,n,a,b⟩ ⟨h,l⟩⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift.printed

