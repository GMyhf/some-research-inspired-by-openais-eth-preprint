import Paper7.CircuitBlocksDeployedRows
import Paper7.CircuitBlocksBoundaryHeaderRead
import Paper7.NativePublicBinaryFiles
import Paper7.NativePhysicalMeasuredDimensions
/-! Decode the actual bounded combined vertex identifier on the local
request tape. The work grid is generated at the end of its source file. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Emit CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl NativeDfsControl.Files NativeBinary
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat

theorem read_number {α:Type} (w n:α→ℕ) (small:∀a,n a≤w a) (fits:∀a,n a<2^w a):
    Prints (fun a=>rawSource (by decide:1≤252) (![w a]) (CircuitEncoding.Code.field (w a) (n a))) (fun a=>tally (n a)):=by
  let size:Term 1:=.var 0;let cap:=top size size;let F:=family size size
  let program:=bindField size size (.constant 0) size (many index true)
  obtain ⟨D,o,f,A,e,clk,write⟩:=physical (by decide:1≤252) F program (succT size) cap
  apply Prints.raw (q:=fun a=>RawFamily.binarySource (by decide:1≤252) (![w a]) (CircuitEncoding.Code.field (w a) (n a))) (copy _) clk
  intro a
  let v:Fin 1→ℕ:=![w a];let xs:=CircuitEncoding.Code.field (w a) (n a);let raw:=memory xs
  let mid:=rows 0 raw (F.rows v)
  have len:xs.length=w a:=CircuitEncoding.Code.field_length ..  
  obtain ⟨grid,old⟩:=power_grid size size v raw
  have present:view mid 0 (w a)=xs:=by
    have same:view mid 0 (w a)=view raw 0 (w a):=by
      rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
      exact old _ (by change 0+i.val<w a;omega)
    exact same.trans (len ▸ memory_view xs)
  have space_:size.eval v≤cap.eval v:=by change size.eval v≤size.eval v+_;omega
  have iter:0<(succT size).eval v:=Nat.zero_lt_succ _
  apply (write v xs iter).trans
  apply (field_bind size size (.constant 0) size (many index true) v mid _ _ (n a) grid le_rfl (small a) le_rfl (by change 0+size.eval v≤cap.eval v;omega) (fits a) present).trans
  rw [many_ _ _ _ _ _ _ (by rw [index_value];exact (small a).trans (Nat.le_succ _)),index_value];rfl

theorem read_from {α:Type} (src:α→Word) (w n:α→ℕ) (small:∀a,n a≤w a) (fits:∀a,n a<2^w a)
    (field:Prints src (fun a=>CircuitEncoding.Code.field (w a) (n a))):Prints src (fun a=>tally (n a)):=by
  have width:Prints src (fun a=>tally (w a)):=field.length_.congr (fun a=>congrArg tally (CircuitEncoding.Code.field_length ..))
  apply (Files.frame src (by decide:1≤252) (fun a=>![w a]) _ _ field).then_ (read_number w n small fits)
  intro i;fin_cases i;exact width

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.read_from
