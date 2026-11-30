import Paper7.NormalBarrierBinaryPathAddress
import Paper7.GlobalLayoutCNFGraph
/-! Read a vertex ID of the pre-existing ordinary graph from the actual
compact edge record. A supplemental witness outlet stores just the ID of
its tap position. Both lengths and original edge numbers are charged. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.OldPorts
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeBinary NativeValueOracle
open NativePhysicalSlots NativePhysicalSlots.File NativeGraphTrial CircuitEncoding.Code
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
abbrev Request:=(g:OriginalGraph)×Fin g.E
def source (q:Request):=pair q.1.source (tally q.2.val)
def limit (side:Bool) (q:Request):=if side then q.1.H else q.1.V
def name (side:Bool) (q:Request):=if side then (q.1.y q.2).val else (q.1.x q.2).val
def extent (q:Request):=(q.1.V.size+q.1.H.size+2)*q.2.val
def offset (side:Bool) (q:Request):=if side then extent q+q.1.V.size else extent q
theorem numbers (side:Bool):Prints source (fun q=>tally (limit side q)):=by
  cases side
  · exact (copy source).first.then_ ((OriginalGraph.field 1).reindex Sigma.fst)
  · exact (copy source).first.then_ ((OriginalGraph.field 2).reindex Sigma.fst)
theorem widths (side:Bool):Prints source (fun q=>tally (limit side q).size):=
  GlobalLayout.CNFGraph.size_from source (limit side) (numbers side)
theorem start:Prints source (fun q=>tally (extent q)):=
  ChoiceGrid.multiply (((widths false).tallyAdd (widths true)).successor.successor) (copy source).second
theorem bits (side:Bool):Prints source (fun q=>field (limit side q).size (name side q)):=by
  let ns:=fun q:Request=>![offset side q,(limit side q).size]
  have at_:Prints source (fun q=>tally (offset side q)):=by
    cases side
    · exact start
    · exact start.tallyAdd (widths false)
  have vals (i:Fin 2):Prints source (fun q=>tally (ns q i)):=by
    fin_cases i
    · exact at_
    · exact widths side
  let data_:=fun q:Request=>q.1.graph.raw
  have ord:=Files.frame source (by decide:2≤252) ns data_ vals (copy source).first.second.first
  obtain ⟨D,o,F,A,e,clk,out⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (.var 0) (.var 1)
  apply ord.raw clk;intro q;apply (out (ns q) (data_ q)).trans
  have h:=edge_fields (endpoints q.1.x q.1.y) q.1.Y q.1.X (memory (data_ q)) 0 (memory_view _) q.2
  cases side
  · simpa only [Nat.zero_add] using h.1
  · simpa only [Nat.zero_add] using h.2.1
theorem number (side:Bool):Prints source (fun q=>tally (name side q)):=by
  have lt (q:Request):name side q<limit side q:=by cases side <;>first | exact (q.1.x q.2).isLt | exact (q.1.y q.2).isLt
  have val (q:Request):BinaryIndex.value (field (limit side q).size (name side q))=name side q:=
    BinaryIndex.field_val _ _ ((lt q).trans (Nat.size_le.mp le_rfl))
  apply (CNFPad.bounded_number source _ (limit side) (bits side) (numbers side) (fun q=>by rw [val];exact (lt q).le)).congr
  intro q;exact congrArg tally (val q)
end Paper7.NormalBarrier.BinaryPath.OldPorts
#print axioms Paper7.NormalBarrier.BinaryPath.OldPorts.number
