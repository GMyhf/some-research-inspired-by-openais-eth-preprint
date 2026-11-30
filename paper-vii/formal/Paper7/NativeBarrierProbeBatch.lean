import Paper7.NativeBarrierProbeQuery
import Paper7.NativeDfsBatchSource
import Paper7.NativeDfsLagrangeSamples

/-! Every ordinate is computed from the same original switch and
coefficient file. The ordinary loop issues the real indexed requests
and preserves all coordinates of every reply. -/
noncomputable section
namespace Paper7.NativeBarrierProbes
open NativeBinary NativeDfsControl NativeDfsControl.Files PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

structure Batch where
  data_:Data
  N:ℕ
  positive:0<N
  room:N≤2^(data_.n+1)

namespace Batch
def source (a:Batch):List Bool:=pair a.data_.context_ (tally a.N)
def output (a:Batch):List Bool:=NativeDfsBatch.collected a.data_.answer a.N

theorem vectors (a:Batch):output a=NativeDfsLagrange.vectors a.data_.w a.data_.ell (a.data_.n+1) a.N
    (fun j=>array a.data_.f a.data_.monic a.data_.degree (a.data_.probe j)):=rfl

theorem extent (a:Batch):a.data_.w+a.data_.ell+a.data_.n+a.N+a.data_.context_.length≤2*a.source.length:=by
  have size_:a.data_.w+a.data_.ell+a.data_.n≤a.data_.context_.length:=by
    simp only [Data.context_,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  simp only [source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  omega

theorem fields_small (a:Batch):a.data_.w≤a.source.length ∧ a.data_.ell≤a.source.length ∧
    a.data_.n≤a.source.length ∧ a.N≤a.source.length ∧ a.data_.context_.length≤a.source.length:=by
  have size_:a.data_.w+a.data_.ell+a.data_.n≤a.data_.context_.length:=by
    simp only [Data.context_,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  simp only [source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  omega

theorem output_size (a:Batch):(output a).length≤(a.source.length+1)^4:=by
  rw [vectors,NativeDfsLagrange.vector_length]
  have small:=fields_small a
  let z:=a.source.length+1
  have w:a.data_.w≤z:=by unfold z;omega
  have l:a.data_.ell≤z:=by unfold z;omega
  have e:a.data_.n+1≤z:=by unfold z;omega
  have nn:a.N≤z:=by unfold z;omega
  calc NativeJetStore.size a.data_.w a.data_.ell (a.data_.n+1)*a.N
      ≤z*(z*z)*z:=Nat.mul_le_mul (Nat.mul_le_mul w (Nat.mul_le_mul l e)) nn
    _=z^4:=by ring

theorem ordinary:∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀a:Batch,
    let P:=C*(a.source.length+1)^e
    ∃u≤P,FileCall.Returns Z o (Fields.word a.source) (Fields.word a.output) u P:=by
  obtain ⟨D,d,B,b,query⟩:=Query.original.returns
  obtain ⟨Z,o,A,i,collect⟩:=NativeDfsBatch.ordinary D d
  have fee:PolyBound (fun n=>(n+1)*(A*(n+(n+1)^4+1)^i+28*(B*(3*n+2)^b))+
      A*(n+(n+1)^4+1)^i+16*(B*(3*n+2)^b)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro a
  let n:=a.source.length
  let T:=B*(3*n+2)^b
  let Q:=A*(n+(n+1)^4+1)^i
  let P:=C*(n+1)^e
  have sz:=fields_small a
  have calls (j:ℕ) (hj:j<a.N):∃u≤T,FileCall.Returns D d
      (Fields.word (pair a.data_.context_ (tally j))) (Fields.word (a.data_.answer j)) u T:=by
    let q:Query:=⟨a.data_,j,hj.trans_le a.room⟩
    obtain ⟨u,hu,run_⟩:=query q
    have len:q.source.length+1≤3*n+2:=by
      change (pair a.data_.context_ (tally j)).length+1≤3*n+2
      rw [NativeDfsLeaf.Product.pair_size]
      simp only [tally,List.length_replicate]
      unfold n
      omega
    have cap:u≤T:=hu.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left len b))
    exact ⟨u,cap,space_mono run_ cap⟩
  let p:NativeDfsBatch.Problem:=⟨a.data_.context_,a.N⟩
  obtain ⟨u,hu,run_⟩:=collect p a.data_.answer T T a.positive calls
  have local_:A*(n+a.output.length+1)^i≤Q:=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left (output_size a) n) 1) i)
  have total:(n+1)*(Q+28*T)+Q+16*T≤P:=pay n
  have time_:u≤(n+1)*(Q+28*T):=by
    exact hu.trans (Nat.mul_le_mul (Nat.add_le_add_right sz.2.2.2.1 1) (Nat.add_le_add_right local_ (28*T)))
  refine ⟨u,by change u≤P;omega,space_mono run_ ?_⟩
  change A*(n+a.output.length+1)^i+16*T≤P
  omega

end Batch
end Paper7.NativeBarrierProbes
#print axioms Paper7.NativeBarrierProbes.Batch.ordinary
