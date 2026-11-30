import Paper7.NormalBarrierExtensionCached
import Paper7.NativeDfsExtensionUniform
import Paper7.NormalBarrierD1Budget
/-! Original charged input to the one-field root. The checked private-site
programs are installed on their actual vertices with no additional wires.
The complete result is the fingerprint's standard field word. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
set_option maxHeartbeats 190000

theorem original_probe_count (q:Contour.ProbesPlan):q.q.N=1+q.q.node.parent.site.E*(2*2^q.q.node.parent.site.a-1):=by
  change NativeDfsSchedule.Point.sheet q.q.node.parent.site.E q.q.node.parent.p q.q.node.point (Fin.last 8)=_
  simp only [NativeDfsSchedule.Point.sheet,Fin.lastCases_last]

def Trial.request (q:Trial):Request:=⟨(q.host.physical q.z).g,(q.host.physical q.z).input⟩
def Trial.answer (q:Trial):=q.request.out

theorem Trial.answer_file (q:Trial) (W:Finset (Finset (Fin q.host.width)))
    (odd:∀A∈W,Odd (OwnedLocals.extensions q.host.model A).card)
    (reject:∀A∉W,(OwnedLocals.extensions q.host.model A).card=0):
    q.answer=(FieldModulus.encoding q.host.n).code (MvPolynomial.eval q.z (Fingerprint.polynomial W)):=by
  rw [←q.host.fingerprint q.z W odd reject]
  exact FieldBridge.complete_bytes q.host.n _
theorem Trial.width (q:Trial):q.answer.length=FieldParameters.degree q.host.graph.s q.host.width:=by
  change (data _ _).length=_
  rw [bit_length];change (originalProfile q.host.graph.s q.host.width).e*1=_
  rw [Nat.mul_one,exact_degree]

structure Given (C:ℕ) where
  trial : Trial
  hidden : ℕ
  feasible : ∀i,trial.host.hidden i≤hidden
  geometry : History.RootBounds trial.host.base C
abbrev Given.file (a:Given C):=a.trial.file
abbrev Given.cached (a:Given C):=a.trial.cached
abbrev Given.answer (a:Given C):=a.trial.answer
abbrev Given.inner (a:Given C):=a.trial.request.file
abbrev Given.gas (K:ℕ) (a:Given C):=(2^a.hidden+1)*D1Budget.rounded K a.trial.host.graph.s a.trial.host.graph.delta

theorem Given.bounds (a:Given C):History.RootBounds a.trial.request.graph C:=
  ⟨a.geometry.positive,a.geometry.degreeSize,a.geometry.precision,a.geometry.jet,a.geometry.wire,a.geometry.left,a.geometry.right⟩

theorem Given.kernel (C:ℕ):∃K:ℕ,DensePacketRing.Timed (Given.inner (C:=C)) Given.answer (Given.gas K):=by
  obtain ⟨D,o,B,b,entry⟩:=ExtensionDirectory.callback
  obtain ⟨Z,k,J,j,K,run_⟩:=NativeDfsExtension.timed D o C 1
  let local_:=fun n:ℕ=>B*(100*(n+1))^b
  let root_:=fun n:ℕ=>J*(n+1)^j
  have pl:PolyBound local_:=(PolyBound.constant B).mul (((PolyBound.constant 100).mul (PolyBound.identity.add (PolyBound.constant 1))).pow b)
  have pr:PolyBound root_:=⟨J,j,fun _=>le_rfl⟩
  have poly:PolyBound (fun n=>root_ n*(local_ n+1)+root_ n+4096*local_ n):=
    ((pr.mul (pl.add (PolyBound.constant 1))).add pr).add ((PolyBound.constant 4096).mul pl)
  obtain ⟨A,d,pay⟩:=poly
  refine ⟨K,Z,k,A,d,?_⟩;intro a
  let phys:=a.trial.host.physical a.trial.z
  let n:=a.inner.length
  let R:=root_ n
  let L:=local_ phys.g.source.length
  let G:=2^a.hidden+1
  let rate:=Rate.gain K phys.g.s phys.g.delta
  have valid:=entry phys a.hidden a.feasible
  have cap:phys.g.p≤1*(phys.g.s+1):=by change 1≤1*(a.trial.host.graph.s+1);omega
  obtain ⟨t,time,ret⟩:=run_ a.trial.request (G*L) L a.bounds cap valid
  have bound:R*(local_ n+1)+R+4096*local_ n≤A*(n+1)^d:=pay n
  have len:phys.g.source.length≤n:=(root_components phys.input).1
  have small:L≤local_ n:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.mul_le_mul_left 100 (Nat.add_le_add_right len 1)) b)
  have work:R*(L+1)≤A*(n+1)^d:=(Nat.mul_le_mul_left R (Nat.add_le_add_right small 1)).trans (by omega)
  have ordinary:t≤(G*⌈rate⌉₊)*(A*(n+1)^d):=D1Budget.pay (Rate.gain_one ..) (Nat.succ_pos _)
    (show (t:ℝ)≤(R:ℝ)*(G*L+1:ℕ)*rate from time) work
  exact ⟨t,ordinary,space_mono ret (by change R+4096*L≤A*(n+1)^d;omega)⟩

theorem Given.complete (C:ℕ):∃K:ℕ,DensePacketRing.Timed (Given.file (C:=C)) Given.answer (Given.gas K) ∧
  DensePacketRing.Timed (Given.cached (C:=C)) Given.answer (Given.gas K):=by
  obtain ⟨K,exec⟩:=Given.kernel C
  have pos (a:Given C):0<a.gas K:=Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive ..)
  exact ⟨K,DensePacketRing.Timed.pre (Trial.prepared.reindex Given.trial) exec pos,
    DensePacketRing.Timed.pre (Trial.from_cache.reindex Given.trial) exec pos⟩
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Given.complete
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Trial.answer_file
