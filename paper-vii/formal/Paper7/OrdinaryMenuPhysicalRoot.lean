import Paper7.OrdinaryMenuPhysicalCharts
import Paper7.GlobalLayoutNativeDecode
import Paper7.NativeDfsHermiteFrame
import Paper7.NativeDfsMeshRunning

/-! Consume the physical complete-probe rows and recover the same
contraction on its real tapered point widths. A named row is an array
of all ordinates; the ordinary decoder constructs its Taylor and
Hermite records itself. Its output contains all power-basis coordinates. -/
noncomputable section
namespace Paper7.OrdinaryMenuDecode.Grid
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical NativeDfsLeaf
open NativeDfsActive NativeDfsActive.History NativeDfsOrigin.Table NativeDfsLagrange.Original
open NativeNetwork NativePackets NativeMesh NativeShadow NativeBudget NativeOrder FinitePrecision
open PermissionCoordinateInput PermissionModulusSchedule PermissionJetRingRegisters TruncatedProbeMenu
open NormalBarrier.QuotientRecovery
open scoped BigOperators Polynomial Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

abbrev rowData (b:Grid):Values b.live.H:=fun v k=>(b.sampled v.1).coords v.2.val k
abbrev table (b:Grid):=ordered b.live.H b.rowData
def result (b:Grid):Recovery.Completed:=⟨b.live,b.table⟩
def incoming (b:Grid):=pair b.z.file (FoldFiles.frames (b.z.order.map (fun t=>(b.sampled t).file)))

abbrev Point:=(b:Grid)×b.z.points
def points (b:Grid):List Point:=b.z.order.map (fun t=>⟨b,t⟩)
def row (v:Point):Word:=recordFile (List.ofFn (v.1.sampled v.2).entry)
def rowFile (v:Point):Word:=(v.1.sampled v.2).file
theorem points_file:Prints incoming (fun b=>FoldFiles.frames ((points b).map rowFile)):=by
  apply (copy incoming).second.congr;intro b;rw [points,List.map_map];rfl
theorem rows_match (b:Grid):(points b).flatMap row=recordFile b.table:=by
  rw [points,List.flatMap_map]
  have k:=PointRecords.flatten_records (q:=b.live.H)
    (b.z.order.map (fun t=>(List.ofFn (b.sampled t).entry : List (Entry b.live.H))))
  simp only [←List.flatMap_def,List.flatMap_map] at k
  apply k.symm.trans;apply congrArg recordFile
  change (List.ofFn (NativeDfsSchedule.Point.Menu.order b.s.a b.z.u)).flatMap _=_
  rw [List.flatMap_def,List.map_ofFn];rfl
theorem file:Prints incoming (fun b=>b.result.problem.output):=by
  let stored : List Sampled → Word := fun xs=>FoldFiles.frames (xs.map Sampled.file)
  let render : Sampled → Word := fun s=>recordFile (List.ofFn s.entry)
  let xs := fun b : Grid=>b.z.order.map b.sampled
  have batch := GlobalLayout.NativeDecode.concat stored id Sampled.file render
    (copy stored) Sampled.collected
  have encoded : Prints incoming (stored ∘ xs) := by
    apply (copy incoming).second.congr
    intro b; simp only [stored,xs,Function.comp_apply,List.map_map,Function.comp_def]
  have raw:Prints incoming (fun b=>recordFile b.table):=by
    apply (encoded.then_ (batch.reindex xs)).congr
    intro b
    have same := rows_match b
    simpa only [xs,points,row,render,id_eq,List.flatMap_map,Function.comp_def] using same
  have ready:Prints incoming (fun b=>b.result.source):=(copy incoming).first.both raw
  exact ready.then_ ((Recovery.Completed.requested.then_ ((Capped.totalize Recovery.recovered).reindex Recovery.Completed.problem)).reindex result)

abbrev ext (b:Grid):=degree b.s.scale
abbrev basis (b:Grid):=twoBasis b.hm (by have h:=b.deg;omega) b.z.ell
def inner (b:Grid)(k:Fin b.live.H.C):Fin (n0 b.s.scale+1):=
  ⟨k.val%b.ext,(dim b.s.scale) ▸ Nat.mod_lt k.val (PermissionModulusSchedule.capacity b.s.scale).2.2.1⟩
def outer (b:Grid)(k:Fin b.live.H.C):Fin b.z.ell:=
  ⟨k.val/b.ext,(Nat.div_lt_iff_lt_mul (PermissionModulusSchedule.capacity b.s.scale).2.2.1).mpr k.isLt⟩
abbrev ix (b:Grid)(k:Fin b.live.H.C):Fin b.f.natDegree×Fin b.z.ell:=((finCongr b.deg).symm (b.inner k),b.outer k)
theorem coordinate (b:Grid)(k:Fin b.live.H.C)(w:ℕ)(x:b.A):
    array b.f b.hm b.deg (Placed.reduceAt b.f w b.z.ell x) (k.val/b.ext) (k.val%b.ext)=reduce w (b.basis.repr x (b.ix k)):=
  Placed.coords b.f b.hm b.deg w b.z.ell x (b.outer k) (b.inner k)
theorem jet (b:Grid)(v:NativeDfsOrigin.Row b.s.a b.z.u b.s.E)(k:Fin b.live.H.C):
    b.rowData v k.val=reduce (b.z.p+extra b.s.E v.1) (b.basis.repr ((localPoly b.F v.1).coeff v.2.val) (b.ix k)):=by
  change array b.f b.hm b.deg ((b.sampled v.1).P.coeff v.2.val) _ _=_
  rw [b.chart,Polynomial.coeff_map];exact b.coordinate k (b.w v.1) _
theorem coordinate_sum (b:Grid)(k:Fin b.live.H.C):
    publicShift b.z.p b.live.H.B (b.result.problem.accumulator k.val)=reduce b.z.p (b.basis.repr (contraction b.N) (b.ix k)):=by
  change publicShift b.z.p b.live.H.B (fold (ordered b.live.H b.rowData) (fun _=>0) k.val)=_
  rw [original_sum]
  have within_:b.z.u≤b.s.a:=NativeDfsSchedule.Point.coordinate
  exact NativeDfsOrigin.Packed.measured b.F (toRational b.f b.z.ell) b.wires_eq
    (b.live.upos.trans_le within_) b.live.upos ((Nat.zero_le _).trans_lt b.s.active) b.retained
    (toRational_injective b.hm b.z.ell) b.numeric.rational b.basis (b.ix k) b.z.p
    (fun v=>b.rowData v k.val) (fun v=>b.jet v k)
def output (b:Grid):List Bool:=words b.z.p b.live.H.C (fun j=>array b.f b.hm b.deg
  (Placed.reduceAt b.f b.z.p b.z.ell (contraction b.N)) (j/b.ext) (j%b.ext))
theorem output_eq (b:Grid):b.result.problem.output=b.output:=by
  unfold output NativeDfsOrigin.Table.Problem.output words
  apply List.flatMap_congr;intro i hi
  let k:Fin b.live.H.C:=⟨i,List.mem_range.mp hi⟩
  exact congrArg (NativeBinary.encode b.z.p) ((b.coordinate_sum k).trans (b.coordinate k b.z.p (contraction b.N)).symm)
theorem ordinary:Prints incoming output:=file.congr output_eq
end Paper7.OrdinaryMenuDecode.Grid
#print axioms Paper7.OrdinaryMenuDecode.Grid.coordinate_sum
#print axioms Paper7.OrdinaryMenuDecode.Grid.ordinary
