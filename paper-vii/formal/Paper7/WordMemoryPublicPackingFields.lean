import Paper7.WordMemoryPublicConsecutiveRows
import Paper7.WordMemoryPublicPackingBits
import Paper7.WordMemoryPublicTimestamp

/-! The fixed data, flag and address lanes surrounding the variable-width
timestamp are actual two-input rows. They read the original active bit
and the selected posted field, and implement the sentinel at the high end. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset)
open ProcessorTrace (pinNo pinWidth requestAt)

def fixedRows (f : Fin n → Family k):Family k:=Static.together (List.ofFn f)
theorem fixed_exact (f : Fin n → Family k) (v : Fin k → ℕ) (r : Fin n → Interpreter.Row)
    (one:∀i,(f i).rows v=[r i]):(fixedRows f).rows v=List.ofFn r:=by
  rw [fixedRows,Static.collected,List.ofFn_eq_map,List.flatMap_map]
  simp only [one]
  rw [←List.map_eq_flatMap,List.ofFn_eq_map]

def rawRef (q : ℕ) (p : SourcePin b B):Sig:=⟨q+(pinNo p).val,false⟩
def maskedRow (q d : ℕ) (p : SourcePin b B):Interpreter.Row:=
  binaryRow d (· && ·) (rawRef q (.active:SourcePin b B)) (rawRef q p)
def endRow (b B q d : ℕ):Interpreter.Row:=
  binaryRow d (fun a _=>!a) (rawRef q (.active:SourcePin b B)) (rawRef q (.active:SourcePin b B))

def lowPin (b B : ℕ) (j : Fin (B+1)):SourcePin b B:=
  if low:j.val<B then .word ⟨j.val,low⟩ else .write
def lowRow (b B q d : ℕ) (j : Fin (B+1)):=maskedRow q (d+j.val) (lowPin b B j)
def highRow (b B q d : ℕ) (j : Fin (b+1)):=if h:j.val<b then
  maskedRow q (d+j.val) (.addr (B:=B) ⟨j.val,h⟩) else endRow b B q (d+j.val)

def maskTemplate (q d : Term k) (p : SourcePin b B):Family k:=
  Static.one d (· && ·) (ProcessorTrace.pin q (.active:SourcePin b B)) (ProcessorTrace.pin q p)
def lowTemplate (b B : ℕ) (q d : Term k):Family k:=
  fixedRows (fun j:Fin (B+1)=>maskTemplate q (offset d j.val) (lowPin b B j))
def highTemplate (b B : ℕ) (q d : Term k):Family k:=
  fixedRows (fun j:Fin (b+1)=>let target:=offset d j.val
    if h:j.val<b then maskTemplate q target (.addr (B:=B) ⟨j.val,h⟩) else
      let act:=ProcessorTrace.pin q (.active:SourcePin b B)
      Static.one target (fun a _=>!a) act act)
theorem low_rows (b B : ℕ) (q d : Term k) (v : Fin k → ℕ):
    (lowTemplate b B q d).rows v=List.ofFn (lowRow b B (q.eval v) (d.eval v)):=fixed_exact _ _ _ (fun _=>rfl)
theorem high_rows (b B : ℕ) (q d : Term k) (v : Fin k → ℕ):
    (highTemplate b B q d).rows v=List.ofFn (highRow b B (q.eval v) (d.eval v)):=by
  apply fixed_exact;intro i;unfold highRow
  split <;>rfl

theorem masked_read (q d : ℕ) (p : SourcePin b B) (m : ℤ → Bool):
    Flat.readRow (maskedRow q d p) m=(requestAt m q (.active:SourcePin b B) && requestAt m q p):=by
  rw [maskedRow,read_binary];simp only [sample,rawRef,Bool.xor_false];rfl

theorem end_read (b B q d : ℕ) (m : ℤ → Bool):
    Flat.readRow (endRow b B q d) m= !requestAt m q (.active:SourcePin b B):=by
  rw [endRow,read_binary];simp only [sample,rawRef,Bool.xor_false];rfl

def hiValue (p : Pins b B) (j : Fin (b+1)):=if h:j.val<b then p .active && p (.addr ⟨j.val,h⟩) else !p .active
theorem low_value (b B q d : ℕ) (m : ℤ → Bool) (fit:q+pinWidth b B ≤ d):
    let out:=rows 0 m (List.ofFn (lowRow b B q d))
    (∀j:Fin (B+1),out (d+j.val:ℕ)=(requestAt m q (.active:SourcePin b B) && requestAt m q (lowPin b B j))) ∧
    ∀a:ℕ,(a<d ∨ d+(B+1) ≤ a) → out a=m a:=by
  apply columns _ _ _ _ (fun _=>rfl);intro i m' keep
  rw [lowRow,masked_read]
  have old (p : SourcePin b B):requestAt m' q p=requestAt m q p:=
    keep _ (by have:=(pinNo p).isLt;omega)
  rw [old,old]
theorem high_value (b B q d : ℕ) (m : ℤ → Bool) (fit:q+pinWidth b B ≤ d):
    let out:=rows 0 m (List.ofFn (highRow b B q d))
    (∀j:Fin (b+1),out (d+j.val:ℕ)=hiValue (requestAt (b:=b) (B:=B) m q) j) ∧
    ∀a:ℕ,(a<d ∨ d+(b+1) ≤ a) → out a=m a:=by
  apply columns
  · intro i;unfold highRow;split <;>rfl
  · intro i m' keep
    have old (p : SourcePin b B):requestAt m' q p=requestAt m q p:=keep _ (by have:=(pinNo p).isLt;omega)
    unfold highRow hiValue;split
    · rw [masked_read,old,old]
    · rw [end_read,old]

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.low_value
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.high_value
