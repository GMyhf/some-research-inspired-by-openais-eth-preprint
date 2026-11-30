import Paper7.MainUniformWordFiles
import Paper7.NativeBinaryCompareTemplate

/-! The two little-endian input words are compared by the ordinary
addressed ripple program. The result is a single Boolean file cell. -/
noncomputable section
namespace Paper7.MainUniform.BinaryOrder
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open RegionHierarchy.Square.Arithmetic

def program:Family 1:=lessTemplate len_ first_ len_ dst
theorem executed (w a b:ℕ) (as_:a<2^w) (bs_:b<2^w):
    let v:Fin 1→ℕ:=![w];let m:=memory (operands w a b)
    view (rows 0 m (program.rows v)) (dst.eval v) 1=[decide (a<b)]:=by
  let m:=memory (operands w a b)
  obtain ⟨x,y⟩:=view_split m 0 (bits w a) (bits w b) (memory_view _)
  rw [length_bits] at x
  rw [length_bits,length_bits,Nat.zero_add] at y
  change [rows 0 m (program.rows ![w]) (w+w)]=_
  rw [program,less_template]
  exact congrArg (fun bit=>[bit]) (less_value w 0 w (w+w) a b m (by omega) le_rfl as_ bs_ x y)

theorem less_ {α:Type} (s:α→Word) (w a b:α→ℕ) (as_:∀x,a x<2^w x) (bs_:∀x,b x<2^w x)
    (left:Words.Out s w (fun x=>(a x:ℤ))) (right:Words.Out s w (fun x=>(b x:ℤ))):
    Computes s (fun x=>[decide (a x<b x)]):=by
  let ctx:=fun i=>pair (bits (w i) (a i)) (bits (w i) (b i))
  have ra:Computes s (fun i=>bits (w i) (a i)):=left.congr (fun i=>by simp only [Int.cast_natCast,encode_cast];rfl)
  have rb:Computes s (fun i=>bits (w i) (b i)):=right.congr (fun i=>by simp only [Int.cast_natCast,encode_cast];rfl)
  have len:Prints ctx (fun i=>tally (w i)):=(copy ctx).first.length_.congr (fun i=>congrArg tally (length_bits ..))
  let v:=fun i=>![w i]
  have hdr:=frame ctx (by decide:1≤252) v (fun i=>operands (w i) (a i) (b i))
    (fun i=>by fin_cases i;exact len) ((copy ctx).first.append (copy ctx).second)
  obtain ⟨D,o,f,A,e,clock,go⟩:=PermissionExposedSliceFile.ordinary program (by decide:1≤252) dst (.constant 1)
  have op:Prints ctx (fun i=>[decide (a i<b i)]):=by
    apply hdr.raw clock;intro i
    exact (go (v i) (operands (w i) (a i) (b i))).trans (executed _ _ _ (as_ i) (bs_ i))
  exact (ra.both rb).then_ op.computes

end Paper7.MainUniform.BinaryOrder
#print axioms Paper7.MainUniform.BinaryOrder.less_
