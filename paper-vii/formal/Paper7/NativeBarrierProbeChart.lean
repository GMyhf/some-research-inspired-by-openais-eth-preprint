import Paper7.NativeLocalDeformation
import Paper7.NativeBarrierProbeRecovery

/-! All recovered coefficients belong to the actual local polynomial
of the same original host. The original graph degree supplies the
probe count; no polynomial or ordinate table is an input witness. -/
noncomputable section
namespace Paper7.NativeBarrierProbes
open NativeNetwork NativePackets NativeBarrierHost NativeDfsControl NativeDfsControl.Files
open PermissionJetRingRegisters Polynomial CircuitLanguages ReductionLanguages
open scoped Polynomial

def Data.originalPacking (a:Data):=packing a.γ a.copies a.switch (NativeBarrier.table (AlgebraWord a.f a.w a.ell) a.h)
def Data.chart (a:Data):Polynomial (AlgebraWord a.f a.w a.ell):=NativeLocalDeformation.polynomial a.originalPacking a.t
def Data.probeCount (a:Data):ℕ:=wires a.originalPacking.P*(2^(a.k+2)-1)+1

theorem Data.chart_values (a:Data) (j:ℕ):a.chart.eval (a.point j)=a.probe j:=
  NativeLocalDeformation.evaluated a.originalPacking a.t (a.point j)

theorem Data.chart_degree (a:Data):a.chart.natDegree<a.probeCount:=
  Nat.lt_succ_of_le (NativeLocalDeformation.degree a.originalPacking a.t)

theorem Recovery.original_chart (a:Recovery) (enough:a.batch.data_.probeCount≤a.batch.N):
    a.polynomial=a.batch.data_.chart:=by
  let q:=a.batch.data_
  letI:Fact (Irreducible (q.f.map PermissionCoordinateUnramified.red)):=⟨a.irreducible⟩
  have sep:=NativeDfsProbe.separated q.f q.monic q.degree q.w q.ell a.batch.N a.w_positive a.ell_positive a.batch.room
  have same:(fun j:Fin a.batch.N=>q.probe j.val)=(fun j=>q.chart.eval (q.point j.val)):=by
    funext j
    exact (q.chart_values j.val).symm
  change NativeProbes.interpolate (fun j:Fin a.batch.N=>q.point j.val) (fun j=>q.probe j.val)=_
  rw [same]
  exact NativeProbes.interpolate_exact _ sep q.chart (q.chart_degree.trans_le enough)

def Recovery.chartOutput (a:Recovery):List Bool:=NativeDfsLagrange.vectors a.batch.data_.w a.batch.data_.ell
  (a.batch.data_.n+1) a.d (fun j=>array a.batch.data_.f a.batch.data_.monic a.batch.data_.degree (a.batch.data_.chart.coeff j))

theorem Recovery.original_file:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀a:Recovery,
    a.batch.data_.probeCount≤a.batch.N→
    let P:=A*(a.source.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word a.source) (Fields.word a.chartOutput) t P:=by
  obtain ⟨D,o,A,e,run_⟩:=Recovery.ordinary
  refine ⟨D,o,A,e,?_⟩
  intro a enough
  have value:=run_ a
  have eq:a.output=a.chartOutput:=by rw [Recovery.output,Recovery.chartOutput,a.original_chart enough]
  rwa [eq] at value

end Paper7.NativeBarrierProbes
#print axioms Paper7.NativeBarrierProbes.Recovery.original_file
