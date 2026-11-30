import Paper7.DensePhysicalGeometry
import Paper7.NativeValueProbeSlots
import Paper7.NativeValueCNFHeader

/-! Only the unprocessed original parent geometry and chosen node number
are present. Run the original graph placement, read its compact pointers,
and group exactly its occupied slots for the dense streaming machine. -/
noncomputable section
namespace Paper7.DenseCreation.Physical.Source
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeBinary
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphWriter NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeValueOracle
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
set_option maxHeartbeats 550000
abbrev At:=NodePoint
abbrev packets_ (q:At):=packets q.parent.site.tag
abbrev placement_ (q:At):=Packing.placement q.parent.site.tag
def hdr (q:At):Fin 3→ℕ:=![q.parent.site.E,q.parent.site.a,packets_ q]
def bits (q:At):Files.Word:=geometry (placement_ q) q.parent.site.Y q.parent.site.X++NativePhysicalSlots.File.words (labels q.parent.site.tag)
def raw (q:At):Files.Word:=rawSource (by decide:3≤252) (hdr q) (bits q)

theorem parentField (i : Fin 9) : Prints NodePoint.file (fun z=>tally (z.parent.fields i)) :=
  (copy NodePoint.file).first.then_ ((NativeDfsActive.field i).reindex NodePoint.parent)
theorem generate:Prints NodePoint.file raw:=by
  let vals:=fun q:At=>NativeGraphMeasure.values q.parent.site.E q.parent.site.V q.parent.site.H q.parent.site.a
  have ns (i:Fin 4):Prints NodePoint.file (fun q=>tally (vals q i)):=by
    fin_cases i
    · exact parentField 0
    · exact parentField 1
    · exact parentField 2
    · exact NodePoint.field 1
  have input:=frame NodePoint.file (by decide:4≤252) vals (fun q=>q.parent.geometry) ns (copy NodePoint.file).first.second.first
  obtain ⟨D,o,F,A,c,clk,out⟩:=ordinary_layout
  apply input.raw clk;intro q;let s:=q.parent.site
  exact congrArg Fields.bits (out s.E s.V s.H s.scale s.delta s.depth s.x s.y s.Y s.X s.pos s.large s.active s.left s.right).1

theorem packets_file:Prints NodePoint.file (fun q=>tally (packets_ q)):=generate.then_ (raw_field hdr bits (by decide:3≤252) 2)
private theorem size_eq (b:ℕ):b.size=Nat.clog 2 (b+1):=by
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    have h:=Nat.le_pow_clog (by decide:1<2) (b+1);omega
  · apply (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr;exact Nat.size_le.mp (Nat.le_refl b.size)
theorem packet_width:Prints NodePoint.file (fun q=>tally (packets_ q).size):=
  (NativePublicNumbers.logarithm_from NodePoint.file (fun q=>packets_ q+1) (fun _=>Nat.zero_lt_succ _) packets_file.successor).congr
    (fun q=>congrArg tally (size_eq (packets_ q)).symm)
abbrev Edge:=(q:At)×Fin q.parent.site.E
def request (e:Edge):Files.Word:=pair (NodePoint.file e.1) (tally e.2.val)
def extent (e:Edge):ℕ:=edgeWidth e.1.parent.site.a (packets_ e.1)*e.2.val
def off (slot:Bool) (e:Edge):ℕ:=if slot then extent e+(packets_ e.1).size else extent e
def width (slot:Bool) (e:Edge):ℕ:=if slot then e.1.parent.site.a else (packets_ e.1).size
def name (slot:Bool) (e:Edge):ℕ:=if slot then (placement_ e.1 e.2).2.val else (placement_ e.1 e.2).1.val
def out (slot:Bool) (e:Edge):Files.Word:=CircuitEncoding.Code.field (width slot e) (name slot e)

theorem extent_file:Prints request (fun e=>tally (extent e)):=by
  have row:=(((packet_width.tallyAdd (NodePoint.field 1)).successor.successor).reindex (fun e:Edge=>e.1))
  exact ChoiceGrid.multiply ((copy request).first.then_ row) (copy request).second

theorem measured (slot:Bool):Prints request (out slot):=by
  let s:=request;let ctx:=fun e:Edge=>e.1;let v:=fun e:Edge=>![off slot e,width slot e,0]
  have h:Prints s (fun e=>tally (packets_ e.1).size):=(copy s).first.then_ (packet_width.reindex ctx)
  have a:Prints s (fun e=>tally e.1.parent.site.a):=(copy s).first.then_ ((NodePoint.field 1).reindex ctx)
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
  let q:=e.1;let g:=geometry (placement_ q) q.parent.site.Y q.parent.site.X
  have full:view (memory (bits q)) 0 (bits q).length=bits q:=memory_view _
  have raw_:view (memory (bits q)) 0 g.length=g:=(view_split (memory (bits q)) 0 g (NativePhysicalSlots.File.words (labels q.parent.site.tag)) full).1
  have f:=edge_fields (placement_ q) q.parent.site.Y q.parent.site.X (memory (bits q)) 0 raw_ e.2
  cases slot
  · simpa only [Nat.zero_add] using f.1
  · simpa only [Nat.zero_add] using f.2.1


def map_ (z : At) : MapFile := ⟨z.parent.site.a,packets_ z,z.parent.site.E,
  lt_of_le_of_lt (Nat.zero_le _) z.parent.site.active,
  placement_ z,(NativeGraphLabels.packed z.parent.site.x z.parent.site.y z.parent.site.scale
    z.parent.site.delta z.parent.site.depth z.parent.site.pos z.parent.site.large z.parent.site.active
    z.parent.site.left z.parent.site.right).1⟩

theorem public_name (slot : Bool) : MainUniform.Numbers.N request (name slot) := by
  let cap := fun e : Edge=>if slot then 2^e.1.parent.site.a else packets_ e.1
  have cf : Prints request (fun e=>tally (cap e)) := by
    cases slot
    · exact (copy request).first.then_ (packets_file.reindex Sigma.fst)
    · exact (copy request).first.then_ ((NodePoint.field 2).reindex Sigma.fst)
  have fits (e : Edge) : name slot e < 2^(width slot e) := by
    cases slot
    · exact (placement_ e.1 e.2).1.isLt.trans (Nat.size_le.mp le_rfl)
    · exact (placement_ e.1 e.2).2.isLt
  have same (e : Edge) : NativeValueOracle.BinaryIndex.value (out slot e)=name slot e :=
    NativeValueOracle.BinaryIndex.field_val _ _ (fits e)
  have h := NativeValueOracle.CNFPad.bounded_number request (out slot) cap (measured slot) cf (fun e => by
    rw [same];cases slot <;> first | exact (placement_ e.1 e.2).1.isLt.le | exact (placement_ e.1 e.2).2.isLt.le)
  exact h.computes.congr (fun e=>congrArg tally (same e))

theorem numbered : Computes NodePoint.file (MapFile.raw ∘ map_) := by
  have dims (i : Fin 3) : Prints NodePoint.file (fun z=>tally ((map_ z).dim i)) := by
    fin_cases i
    · exact parentField 0
    · exact packets_file
    · exact NodePoint.field 2
  have entries := MainUniform.Records.table NodePoint.file (fun z=>z.parent.site.E) (fun z=>(map_ z).named)
    (parentField 0).computes ((public_name false).both (public_name true))
  exact (tuple_written NodePoint.file (fun z=>(map_ z).dim) dims).computes.both entries

theorem original : Computes NodePoint.file (fun z=>MainUniform.Records.serial (List.ofFn (fun k=>((map_ z).geom k).file))) :=
  numbered.then_ (MapFile.output.reindex map_)

end Paper7.DenseCreation.Physical.Source
#print axioms Paper7.DenseCreation.Physical.Source.numbered
#print axioms Paper7.DenseCreation.Physical.Source.original
