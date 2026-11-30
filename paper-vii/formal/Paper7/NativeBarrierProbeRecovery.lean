import Paper7.NativeBarrierProbeBatch
import Paper7.NativeBarrierProbeCoefficients
import Paper7.NativeDfsLagrangeOutput

/-! One original file drives point generation, every complete probe,
and the actual Lagrange machine. The saved context supplies the same
monic coefficients to recovery. -/
noncomputable section
namespace Paper7.NativeBarrierProbes
open NativeBinary NativeDfsControl NativeDfsControl.Files FinitePrecision PermissionJetRingRegisters
open Polynomial CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open scoped Polynomial

structure Recovery where
  batch:Batch
  d:ℕ
  w_positive:0<batch.data_.w
  ell_positive:0<batch.data_.ell
  irreducible:Irreducible (batch.data_.f.map PermissionCoordinateUnramified.red)

namespace Recovery
def source (a:Recovery):List Bool:=pair a.batch.source (tally a.d)
def polynomial (a:Recovery):Polynomial (AlgebraWord a.batch.data_.f a.batch.data_.w a.batch.data_.ell):=
  NativeProbes.interpolate (fun i:Fin a.batch.N=>a.batch.data_.point i.val) (fun i=>a.batch.data_.probe i.val)
def output (a:Recovery):List Bool:=NativeDfsLagrange.vectors a.batch.data_.w a.batch.data_.ell
  (a.batch.data_.n+1) a.d (fun j=>array a.batch.data_.f a.batch.data_.monic a.batch.data_.degree (a.polynomial.coeff j))
def received (a:Recovery):List Bool:=pair a.batch.output a.source
def dims (a:Recovery):Fin 5→ℕ:=![a.batch.data_.w,a.batch.data_.ell,a.batch.data_.n,a.batch.N,a.d]

theorem before:Prints source (fun a=>a.batch.source):=(copy source).first

theorem fields (j:Fin 5):Prints received (fun a=>tally (a.dims j)):=by
  have all_:=copy received
  fin_cases j
  · exact all_.second.first.first.first
  · exact all_.second.first.first.second.first
  · exact all_.second.first.first.second.second.first
  · exact all_.second.first.second
  · exact all_.second.second

theorem coefficients:Prints received (fun a=>a.batch.data_.coefficients):=by
  have original_:Prints received (fun a=>a.batch.data_.context_):=(copy received).second.first.first
  exact original_.then_ (Data.coefficients_file.reindex (fun a:Recovery=>a.batch.data_))

theorem resumed:Prints received output:=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=NativeDfsLagrange.ordinary
  have samples:Prints received (fun a=>a.batch.output):=(copy received).first
  have payload:=samples.append coefficients
  have request:=frame received (by decide:5≤252) dims (fun a=>a.batch.output++a.batch.data_.coefficients) fields payload
  apply request.raw time
  intro a
  exact run_ a.batch.data_.f a.batch.data_.monic a.batch.data_.n a.batch.data_.degree ⟨a.irreducible⟩
    a.batch.data_.w a.batch.data_.ell a.batch.N a.d a.w_positive a.ell_positive a.batch.positive a.batch.room a.batch.data_.probe

theorem ordinary:∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀a:Recovery,
    let P:=C*(a.source.length+1)^e
    ∃u≤P,FileCall.Returns Z o (Fields.word a.source) (Fields.word a.output) u P:=by
  obtain ⟨D,d,B,b,collect⟩:=Batch.ordinary
  obtain ⟨Z,o,A,i,join_⟩:=callback before resumed D d
  have fee:PolyBound (fun n=>A*(n+(n+1)^4+1)^i+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro a
  let n:=a.source.length
  have smaller:a.batch.source.length≤n:=by
    change a.batch.source.length≤(pair a.batch.source (tally a.d)).length
    rw [NativeDfsLeaf.Product.pair_size]
    omega
  have outsize:a.batch.output.length≤(n+1)^4:=(Batch.output_size a.batch).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right smaller 1) 4)
  obtain ⟨t,ht,run_⟩:=collect a.batch
  obtain ⟨u,hu,done_⟩:=join_ a t (B*(a.batch.source.length+1)^b) run_
  have local_:A*(n+a.batch.output.length+1)^i≤A*(n+(n+1)^4+1)^i:=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) i)
  have child_:B*(a.batch.source.length+1)^b≤B*(n+1)^b:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right smaller 1) b)
  have total:A*(n+(n+1)^4+1)^i+B*(n+1)^b≤C*(n+1)^e:=pay n
  refine ⟨u,?_,space_mono done_ ?_⟩
  · change u≤C*(n+1)^e
    change u≤A*(n+a.batch.output.length+1)^i+t at hu
    omega
  · change A*(n+a.batch.output.length+1)^i+B*(a.batch.source.length+1)^b≤C*(n+1)^e
    omega

end Recovery
end Paper7.NativeBarrierProbes
#print axioms Paper7.NativeBarrierProbes.Recovery.ordinary
