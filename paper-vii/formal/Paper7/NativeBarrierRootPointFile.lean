import Paper7.NativeBarrierRootPointRequest

/-! The real point query generates every field probe, runs the actual
carry evaluation and Lagrange machine, and emits the original full
Hermite row records at that point's unchanged nominal precision. -/
noncomputable section
namespace Paper7.NativeBarrierRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsOrigin.Table
open NativeBarrierProbes PermissionJetRingRegisters PermissionCoordinateInput NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

attribute [local irreducible] Root.M Root.C n0

def Point.recovery (q:Point):NativeBarrierProbes.Recovery where
  batch:=⟨q.data_,q.root.N,by change 0<_+1;omega,by
    change q.root.N≤2^(n0 q.root.s+1)
    rw [←dim]
    exact q.room⟩
  d:=q.d
  w_positive:=q.root.p_positive.trans_le (Nat.le_add_right ..)
  ell_positive:=q.root.ell_positive
  irreducible:=PermissionModulusLift.irreducible q.root.s

theorem Point.request:Prints Point.source (fun q=>q.recovery.source):=
  (Point.context.both Point.probes_field).both (Point.field 9)

def Point.coefficients (q:Point):List Bool:=q.recovery.chartOutput

theorem Point.recovered:Computes (fun q:Point=>q.recovery.source) Point.coefficients:=by
  obtain ⟨D,o,A,e,run_⟩:=NativeBarrierProbes.Recovery.original_file
  exact ⟨D,o,A,e,fun q=>run_ q.recovery q.count_probes.le⟩

theorem Point.coefficient_file:Computes Point.source Point.coefficients:=Point.request.computes.then_ Point.recovered

def Point.coords (q:Point) (j i:ℕ):FinitePrecision.Word q.w:=
  array q.data_.f q.data_.monic q.data_.degree (q.data_.chart.coeff j)
    (i/(n0 q.root.s+1)) (i%(n0 q.root.s+1))
def Point.recordsInput (q:Point):PointRecords.Input_:=⟨q.root.parent,q.t,q.coords⟩
def Point.entries (q:Point):List (Entry q.root.parent):=q.recordsInput.records

theorem Point.raw_coefficients (q:Point):q.coefficients=NativeDfsActive.Rows.contents q.v q.coords:=by
  unfold Point.coefficients NativeBarrierProbes.Recovery.chartOutput Point.recovery
    NativeDfsLagrange.vectors NativeDfsActive.Rows.contents NativeMoment.blocks
  unfold Point.v NativeGeneralPoint.output
  unfold Root.C
  rfl

def Point.received (q:Point):List Bool:=pair q.coefficients q.source

theorem Point.row_source:Prints Point.received (fun q=>q.recordsInput.source):=by
  have fields (j:Fin 11):Prints Point.received (fun q=>tally (q.v j)):=
    (snd_ Point.coefficients Point.source).then_ (Point.field j)
  have bytes_:Prints Point.received (fun q=>NativeDfsActive.Rows.contents q.v q.coords):=
    (fst_ Point.coefficients Point.source).congr Point.raw_coefficients
  exact frame Point.received (by decide:11≤252) Point.v
    (fun q=>NativeDfsActive.Rows.contents q.v q.coords) fields bytes_

theorem Point.received_file:Computes Point.source Point.received:=by
  change Computes Point.source (fun q=>pair (q.coefficients) (q.source))
  exact Computes.concurrent Point.coefficient_file

#print axioms Paper7.NativeBarrierRecovery.Point.received_file

attribute [local irreducible] Computes Prints PointRecords.Input_.source
  PointRecords.Input_.records recordFile

theorem Point.records_writer:
    Computes (fun q:Point=>q.recordsInput.source) (fun q=>recordFile q.entries):=by
  unfold Point.entries
  exact Prints.computes (Prints.reindex PointRecords.point_records Point.recordsInput)

#print axioms Paper7.NativeBarrierRecovery.Point.records_writer

theorem Point.row_file:Computes Point.source (fun q=>q.recordsInput.source):=
  Computes.then_ Point.received_file (Prints.computes Point.row_source)

theorem Point.original_records:Computes Point.source (fun q=>recordFile q.entries):=
  Computes.then_ Point.row_file Point.records_writer

end Paper7.NativeBarrierRecovery
#print axioms Paper7.NativeBarrierRecovery.Point.original_records
