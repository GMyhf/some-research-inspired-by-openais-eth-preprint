import Paper7.NativeValueProbeRaised
import Paper7.NativeValueRawRetarget
import Paper7.NativePublicNumberFiles
import Paper7.NativeGraphPhysicalPlacement

/-! Read the actual packet and slot of one original edge. The
uniform program starts with the parent file, runs the graph-only
placement, and slices its compact emitted edge records. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeSlots
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeBinary
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphWriter NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints PermissionModulusLift.lifted
set_option maxHeartbeats 650000
abbrev At:=ModeSample.At
abbrev packets_ (q:At):=packets q.level.s.tag
abbrev placement_ (q:At):=placement q.level.s.tag
def hdr (q:At):Fin 3→ℕ:=![q.level.s.E,q.level.s.a,packets_ q]
def bits (q:At):Files.Word:=geometry (placement_ q) q.level.s.Y q.level.s.X++NativePhysicalSlots.File.words (labels q.level.s.tag)
def raw (q:At):Files.Word:=rawSource (by decide:3≤252) (hdr q) (bits q)

theorem at_field (i:Fin 9):Prints ModeSample.raw (fun q=>tally ((q.level.q q.t).node.sheet i)):=
  ProbeRaised.npoint.then_ ((NodePoint.field i).reindex (fun q:At=>(q.level.q q.t).node))
theorem generate:Prints ModeSample.raw raw:=by
  let vals:=fun q:At=>NativeGraphMeasure.values q.level.s.E q.level.s.V q.level.s.H q.level.s.a
  have ns (i:Fin 4):Prints ModeSample.raw (fun q=>tally (vals q i)):=by
    fin_cases i
    · exact ProbeRaised.field_ 0
    · exact ProbeRaised.field_ 1
    · exact ProbeRaised.field_ 2
    · exact at_field 1
  have input:=frame ModeSample.raw (by decide:4≤252) vals (fun q=>q.level.z.geometry) ns ProbeRaised.parent.second.first
  obtain ⟨D,o,F,A,c,clk,out⟩:=ordinary_layout
  apply input.raw clk;intro q;let s:=q.level.s
  exact congrArg Fields.bits (out s.E s.V s.H s.scale s.delta s.depth s.x s.y s.Y s.X s.pos s.large s.active s.left s.right).1

theorem packets_file:Prints ModeSample.raw (fun q=>tally (packets_ q)):=generate.then_ (raw_field hdr bits (by decide:3≤252) 2)
theorem size_eq (b:ℕ):b.size=Nat.clog 2 (b+1):=by
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    have h:=Nat.le_pow_clog (by decide:1<2) (b+1);omega
  · apply (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr;exact Nat.size_le.mp (Nat.le_refl b.size)
theorem packet_width:Prints ModeSample.raw (fun q=>tally (packets_ q).size):=
  (NativePublicNumbers.logarithm_from ModeSample.raw (fun q=>packets_ q+1) (fun _=>Nat.zero_lt_succ _) packets_file.successor).congr
    (fun q=>congrArg tally (size_eq (packets_ q)).symm)
abbrev Edge:=(q:At)×Fin q.level.s.E
def request (e:Edge):Files.Word:=pair (ModeSample.raw e.1) (tally e.2.val)
def extent (e:Edge):ℕ:=edgeWidth e.1.level.s.a (packets_ e.1)*e.2.val
def off (slot:Bool) (e:Edge):ℕ:=if slot then extent e+(packets_ e.1).size else extent e
def width (slot:Bool) (e:Edge):ℕ:=if slot then e.1.level.s.a else (packets_ e.1).size
def name (slot:Bool) (e:Edge):ℕ:=if slot then (placement_ e.1 e.2).2.val else (placement_ e.1 e.2).1.val
def out (slot:Bool) (e:Edge):Files.Word:=CircuitEncoding.Code.field (width slot e) (name slot e)

theorem extent_file:Prints request (fun e=>tally (extent e)):=by
  have row:=(((packet_width.tallyAdd (at_field 1)).successor.successor).reindex (fun e:Edge=>e.1))
  exact ChoiceGrid.multiply ((copy request).first.then_ row) (copy request).second

theorem measured (slot:Bool):Prints request (out slot):=by
  let s:=request;let ctx:=fun e:Edge=>e.1;let v:=fun e:Edge=>![off slot e,width slot e,0]
  have h:Prints s (fun e=>tally (packets_ e.1).size):=(copy s).first.then_ (packet_width.reindex ctx)
  have a:Prints s (fun e=>tally e.1.level.s.a):=(copy s).first.then_ ((at_field 1).reindex ctx)
  have ns (j:Fin 3):Prints s (fun e=>tally (v e j)):=by
    fin_cases j
    · cases slot
      · exact extent_file
      · exact extent_file.tallyAdd h
    · cases slot
      · exact h
      · exact a
    · exact constant s []
  have file_:=reheader (src:=s) (by decide:3≤252) (fun e:Edge=>hdr e.1) v (fun e=>bits e.1)
    ((copy s).first.then_ (generate.reindex ctx)) ns
  obtain ⟨D,o,F,A,c,clk,result⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 3) (by decide) (.var 0) (.var 1)
  apply file_.raw clk;intro e;apply (result (v e) (bits e.1)).trans
  let q:=e.1;let g:=geometry (placement_ q) q.level.s.Y q.level.s.X
  have full:view (memory (bits q)) 0 (bits q).length=bits q:=memory_view _
  have raw_:view (memory (bits q)) 0 g.length=g:=(view_split (memory (bits q)) 0 g (NativePhysicalSlots.File.words (labels q.level.s.tag)) full).1
  have f:=edge_fields (placement_ q) q.level.s.Y q.level.s.X (memory (bits q)) 0 raw_ e.2
  cases slot
  · simpa only [Nat.zero_add] using f.1
  · simpa only [Nat.zero_add] using f.2.1

end Paper7.NativeValueOracle.ProbeSlots
#print axioms Paper7.NativeValueOracle.ProbeSlots.generate
#print axioms Paper7.NativeValueOracle.ProbeSlots.measured
