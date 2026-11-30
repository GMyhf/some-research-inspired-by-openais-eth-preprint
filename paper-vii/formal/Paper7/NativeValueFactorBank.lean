import Paper7.NativeValueQueryLists
import Paper7.NativeDfsLeafEmptyProduct
import Paper7.NativeDfsLeafBareSource
import Paper7.NativeDfsRawFiles
import Paper7.CircuitOracleWitnessTokenKernel

/-! After a nonadaptive query batch every factor is a present fixed-width
ring word. A real ordinary reader extracts a requested row from this flat
bank, including the empty coefficient array at zero width. -/
noncomputable section
namespace Paper7.NativeValueOracle.Factors
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

structure Bank where
  s:ℕ
  w:ℕ
  ell:ℕ
  N:ℕ
  factor:Fin N→Element s w ell

def Bank.B (z:Bank):ℕ:=z.ell*degree z.s*z.w
def Bank.row (z:Bank) (i:Fin z.N):Files.Word:=block z.s z.w z.ell (z.factor i)
def Bank.data (z:Bank):Files.Word:=(List.finRange z.N).flatMap z.row
def Bank.file (z:Bank):Files.Word:=Files.pair (tally z.B) z.data
abbrev At:Type:=Σz:Bank,Fin z.N
def At.source (a:At):Files.Word:=Files.pair a.1.file (tally a.2.val)

theorem row_width (a:At):(a.1.row a.2).length=a.1.B:=width ..

theorem read_memory (a:At):view (memory a.1.data) (a.2.val*a.1.B) a.1.B=a.1.row a.2:=by
  let z:=a.1;let i:=a.2
  have length_:(z.row i).length=z.B:=row_width a
  rw [view_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn];exact length_.symm
  · intro j l r
    have hj:j<z.B:=by rwa [List.length_ofFn] at l
    have hi:i.val<(List.finRange z.N).length:=by rw [List.length_finRange];exact i.isLt
    have at_:=WitnessScript.block_at (List.finRange z.N) z.row z.B (fun q _=>width ..) i.val j hi hj
    have ix:(List.finRange z.N)[i.val]=i:=by apply Fin.ext; simp only [List.getElem_finRange];rfl
    rw [ix,List.getElem?_eq_getElem r] at at_
    simp only [List.getElem_ofFn]
    change memory z.data (↑(i.val*z.B+j):ℤ)=_
    have pos_:¬(↑(i.val*z.B+j):ℤ)<0:=by omega
    simpa only [memory,Streaming.sym,if_neg pos_,Int.toNat_natCast] using
      (show ((z.data[i.val*z.B+j]?).getD false)=(z.row i)[j] from congrArg (fun q:Option Bool=>q.getD false) at_)

theorem reader:Prints At.source (fun a=>a.1.row a.2):=by
  let ns:=fun a:At=> ![a.2.val,a.1.B]
  let xs:=fun a:At=>a.1.data
  have parts:=copy At.source
  have hdr (j:Fin 2):Prints At.source (fun a=>tally (ns a j)):=by
    fin_cases j
    · exact parts.second
    · exact parts.first.first
  have framed:=frame At.source (by decide:2≤252) ns xs hdr parts.first.second
  let j:Term 2:=.var 0;let w:Term 2:=.var 1
  obtain ⟨D,o,f,C,e,clk,printed⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (j.times w) w
  apply framed.raw clk;intro a
  apply (printed (ns a) (xs a)).trans
  simp only [Family.rows,Interpreter.rows,Term.times_value]
  exact read_memory a

end Paper7.NativeValueOracle.Factors
#print axioms Paper7.NativeValueOracle.Factors.reader
