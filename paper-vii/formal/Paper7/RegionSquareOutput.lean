import Paper7.RegionSquareLayout
import Paper7.NativeBinaryGeometrySplit
/-! Print exactly w+1 big-endian bits for the number of satisfying
assignments of the full original instance, including its leading zeros. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Instance.output (s:Instance):Word:=(Arithmetic.bits (width s.b+1) s.count).reverse
def Instance.returned (s:Instance):Word:=Arithmetic.bits (wordWidth s.b) s.count
def Instance.finalFrame (s:Instance):Word:=pair s.returned s.source

theorem decoded (s:Instance):NativeJetBinaryPower.exponent s.output=s.count:=
  NativeJetBinaryPower.padded_exact _ _ (count_bound s)

theorem saved_prefix (s:Instance):view (memory s.returned) 0 (width s.b+1)=Arithmetic.bits (width s.b+1) s.count:=by
  let l:=width s.b+1;let h:=wordWidth s.b-l
  have fit:l+h=wordWidth s.b:=Nat.add_sub_of_le (word_room s.b)
  let low:=Arithmetic.bits l s.count
  let rest:=Arithmetic.bits h (s.count/2^l)
  have line:s.returned=low++rest:=by
    change BitStream.low (wordWidth s.b) s.count []=_
    rw [←fit];exact NativeBinaryGeometrySplit.low_split .. 
  have h0:view (memory s.returned) 0 (low++rest).length=low++rest:=by rw [←line];exact memory_view _
  have part: view (memory s.returned) 0 low.length=low:=(view_split _ _ low rest h0).1
  rw [Arithmetic.length_bits] at part;exact part

theorem original_output:Prints Instance.finalFrame Instance.output:=by
  let src:=Instance.finalFrame
  let rd:=copy src
  have B:Prints src (fun s=>tally s.b):=rd.second.first
  have t:=NativePublicNumbers.logarithm_from src (fun s=>s.b+1) (fun _=>Nat.zero_lt_succ _) B.successor
  have heads (i:Fin 2):Prints src (fun s=>tally ((![s.b,publicWidth s.b]:Fin 2→ℕ) i)):=by
    fin_cases i
    · exact B
    · exact t
  let w:Term 2:=((((Term.var 0).times (.var 0)).plus (.var 1)).plus (.constant 1))
  let v:=fun s:Instance=>![s.b,publicWidth s.b]
  have wEq (s:Instance):w.eval (v s)=width s.b+1:=by
    simp only [w,Term.plus,Term.eval,Bin.eval,Term.times_value,v,Matrix.cons_val_zero,Matrix.cons_val_one]
    rfl
  have file:=frame src (by decide:2≤252) v Instance.returned heads rd.first
  obtain ⟨D,o,f,A,e,clock,copy_⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide:2≤252) (.constant 0) w
  have prefix_:Prints src (fun s=>Arithmetic.bits (width s.b+1) s.count):=by
    apply file.raw clock;intro s
    have eq:=copy_ (v s) s.returned;simp only [Family.rows,rows,Term.eval,wEq] at eq
    exact eq.trans (saved_prefix s)
  exact prefix_.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex (fun s:Instance=>Arithmetic.bits (width s.b+1) s.count))

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.original_output
#print axioms Paper7.RegionHierarchy.Square.decoded
