import Paper7.FinitePrecisionEffective
import Paper7.RegionSquareArithmetic
import Paper7.NativeWordOddInverse
import Paper7.NativeBinarySubtractTemplate

/-! Fixed ordinary word transducers for the arithmetic entries of AL2.
The only numeric payload is the little-endian demanded residue itself.
Newton inversion runs on that payload at its actual measured width. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open RegionHierarchy.Square.Arithmetic (bits length_bits)
open FinitePrecision (Word)

private def widthT : Term 1 := .var 0
private def dst : Term 1 := widthT.plus widthT
private def after_ : Term 1 := dst.plus widthT
private def subCode : Family 1 :=
  subTemplate widthT (.constant 0) widthT dst (after_.plus widthT)
private def invCode : Family 1 := NativeWordNewton.program widthT (.constant 0) widthT

theorem subtract {α:Type} (s:α→Files.Word) (h x y:α→ℕ)
    (l:Prints s (fun i=>bits (h i) (x i))) (r:Prints s (fun i=>bits (h i) (y i))):
    Prints s (fun i=>encode (h i) ((x i:Word (h i))-(y i:Word (h i)))):=by
  let v:=fun (i:α) (_:Fin 1)=>h i
  let raw:=fun i=>bits (h i) (x i)++bits (h i) (y i)
  have w:Prints s (fun i=>tally (h i)):=l.length_.congr (fun i=>congrArg tally (length_bits ..))
  have req:=frame s (by decide:1≤252) v raw (fun _=>w) (l.append r)
  obtain ⟨D,o,f,A,e,clk,read_⟩:=PermissionExposedSliceFile.ordinary subCode (by decide:1≤252) after_ widthT
  apply req.raw clk;intro i
  let n:=h i;let m:=memory (raw i)
  have pair_:=view_split m 0 (bits n (x i)) (bits n (y i)) (memory_view (raw i))
  rw [length_bits,length_bits,Nat.zero_add] at pair_
  apply (read_ (v i) (raw i)).trans
  rw [subCode,sub_template]
  exact word_sub n 0 n (n+n) (n+n+n+n) m (x i:Word n) (y i:Word n) (by omega) le_rfl
    (by omega) (pair_.1.trans (encode_cast ..).symm) (pair_.2.trans (encode_cast ..).symm)

theorem invert {α:Type} (s:α→Files.Word) (h x:α→ℕ)
    (data_:Prints s (fun i=>bits (h i) (x i))) (allowed:∀i,h i=0 ∨ Odd (x i)):
    Prints s (fun i=>encode (h i) (Ring.inverse (x i:Word (h i)))):=by
  let v:=fun (i:α) (_:Fin 1)=>h i
  let raw:=fun i=>bits (h i) (x i)
  have w:Prints s (fun i=>tally (h i)):=data_.length_.congr (fun i=>congrArg tally (length_bits ..))
  have req:=frame s (by decide:1≤252) v raw (fun _=>w) data_
  obtain ⟨D,o,f,A,e,clk,read_⟩:=PermissionExposedSliceFile.ordinary invCode (by decide:1≤252)
    (NativeWordNewton.accumulator widthT widthT) widthT
  apply req.raw clk;intro i;apply (read_ (v i) (raw i)).trans
  let n:=h i;let m:=memory (raw i)
  have input:view m 0 n=bits n (x i):=by simpa only [raw,length_bits] using memory_view (raw i)
  rcases allowed i with empty|odd_
  · change view _ _ (h i)=encode (h i) _
    simp only [empty,encode,BitStream.low,view]
  · exact (NativeWordNewton.inverted widthT (.constant 0) widthT (v i) m (x i) odd_
      (by change 0+n≤n;omega) input).2

theorem ring_table {α:Type} (s:α→Files.Word) (h x y:α→ℕ) (op:RingOp)
    (l:Prints s (fun i=>bits (h i) (x i))) (r:Prints s (fun i=>bits (h i) (y i))):
    Prints s (fun i=>encode (h i) (op.eval (x i:Word (h i)) (y i:Word (h i)))):=by
  cases op with
  | add=>
    apply (RegionHierarchy.Square.Arithmetic.calculated s h x y false l r).congr
    intro i;change bits (h i) (x i+y i)=encode (h i) ((x i:Word (h i))+(y i:Word (h i)))
    rw [←Nat.cast_add,encode_cast];rfl
  | sub=>exact subtract s h x y l r
  | mul=>
    apply (RegionHierarchy.Square.Arithmetic.calculated s h x y true l r).congr
    intro i;change bits (h i) (x i*y i)=encode (h i) ((x i:Word (h i))*(y i:Word (h i)))
    rw [←Nat.cast_mul,encode_cast];rfl

end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.ring_table
#print axioms Paper7.EffectivePrecision.Indexed.invert
