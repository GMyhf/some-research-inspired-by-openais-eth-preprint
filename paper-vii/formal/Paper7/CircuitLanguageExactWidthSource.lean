import Paper7.CircuitLanguageExactWidthScan
import Paper7.CircuitLanguageCountSourceMeaning
import Paper7.CircuitOracleCircuitDimensions
import Paper7.CircuitLanguageDecoderTape

/-! One ordinary machine reads a binary, self-delimiting external width
and the original x, measures x, writes the seven-track flattened source,
and rewinds the complete output. Its budget is polynomial in |x|+m. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open Relativized Relativized.Counter Counter.CountBank WordSimulation.MultiTape ReductionLanguages NativeBoolean

def request (x : Input) (m : ℕ):Input:=Fields.word (Fields.natField m++Fields.bits x)
def intermediate (x : Input) (m : ℕ):Input:=QueryStream.binarySource (parameters x m) (prefixBits x)
def sourceCode:Piece 13:=(((WidthReader.parser.thenDo measureInput).thenDo (.arith (code_ head_))).thenDo rawPart).thenDo (.write (bytes .blank))
def fee (n m : ℕ):=WidthReader.price m (Fields.width m)+1+(2*n+1)+1+price head_ n m+1+13*n+1+8

theorem spelling (x : Input) (m : ℕ):
    (word_ head_ x.1 m++glyphs (Fields.bits x))++bytes .blank=Fields.bits (intermediate x m):=by
  rw [intermediate,QueryStream.binarySource,Source.encoded]
  let n:=x.1
  have L:(prefixBits x).length=n+(1+(n+m))-m:=by simp [prefixBits,Fields.unary,Fields.bits,n];omega
  have N:(prefixBits x).length+m=n+(1+(n+m)):=by omega
  simp only [QueryStream.sourceFile,parameters,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,N,
    List.flatMap_append,List.flatMap_singleton]
  simp only [prefixBits,Fields.unary,List.map_append,List.map_replicate,List.map_singleton,List.flatMap_append,
    List.flatMap_map,List.flatMap_singleton,head_,word_,Span.word,copies,glyphs,bytes,
    List.replicate_add,List.replicate_one,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
  rfl

theorem written (x : Input) (m : ℕ) (A : Word→Bool):
    ∃d,Runs sourceCode (request x m) A Data.empty d (fee x.1 m) ∧ d.word=Fields.bits (intermediate x m):=by
  let n:=x.1
  let B:=Fields.width m
  let l:=Fields.natField m
  let xs:=Fields.bits x
  let src:=request x m
  have cap:l.length=2*B+1:=Fields.field_size m
  have len:xs.length=n:=List.length_ofFn
  have p:=CircuitScan.field_read B m xs A (Fields.width_pos m)
  change Runs WidthReader.parser (Fields.word (Fields.unary B++(CircuitEncoding.Code.field B m++xs))) A Data.empty _ _ at p
  rw [←List.append_assoc] at p
  change Runs WidthReader.parser src A Data.empty (WidthReader.data (2*B+1) m 0) (WidthReader.price m B) at p
  rw [←cap,Suffix.decoded_boundary] at p
  have measured:=Suffix.counted l xs A m
  rw [len] at measured
  let s:=bank n m 0 (empty [])
  let pre:=word_ head_ n m
  have h:=header_run head_ n m []
  rw [List.nil_append] at h
  have insert:=run_arith src A (l.length:ℤ) h
  have prefixRun:Runs ((WidthReader.parser.thenDo measureInput).thenDo (.arith (code_ head_))) src A Data.empty
      (data_ l pre s.reg) (WidthReader.price m B+1+(2*n+1)+1+price head_ n m):=run_join (run_join p measured) insert
  have original:=scanned l xs pre s.reg A
  rw [len] at original
  let z:=data_ (l++xs) (pre++glyphs xs) s.reg
  have end_:=run_write (bytes .blank) src A z
  rw [bytes_length] at end_
  exact ⟨_,run_join (run_join prefixRun original) end_,spelling x m⟩

theorem intermediate_length (x : Input) (m : ℕ):(intermediate x m).1=7*(4*x.1+2*m+4):=by
  rw [intermediate,QueryStream.binary_length,QueryStream.source_length]
  simp [parameters,prefixBits,Fields.unary,Fields.bits];omega

def sourceMachine:=warm sourceCode
def sourcePort:Fin sourceMachine.k:=Counter.port 13

theorem materialized (x : Input) (m : ℕ):Decoder.At sourceMachine sourcePort (request x m) (intermediate x m)
    (fee x.1 m+(intermediate x m).1+4):=by
  obtain ⟨d,path,same⟩:=written x m (fun _=>false)
  obtain ⟨t,ht,stop,home,cells⟩:=warmed path
  rw [same] at ht cells
  simp only [Fields.bits,List.length_ofFn] at ht
  rw [Fields.word_bits] at cells
  exact ⟨t,ht,stop,home,cells⟩

theorem source_price (n m : ℕ):fee n m+7*(4*n+2*m+4)+4≤400*(n+m+2)^2:=by
  have b:Fields.width m≤n+m+2:=by unfold Fields.width;have h:=Nat.log2_le_self m;omega
  have h:Fields.width m*(10*m+5+2)≤(n+m+2)*(10*(n+m+2)+7):=Nat.mul_le_mul b (by omega)
  rw [fee,price_head,WidthReader.price]
  nlinarith

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.materialized
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.source_price
