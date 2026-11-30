import Paper7.QuantumPrimeDirectExecution
import Paper7.CircuitBlocksD2MeasuredInteger

/-! The actual ket or prefix-marginal circuit source is sufficient for
the complete fallback computation, including the prime loop, local
archive, CRT, radix carry, and the final four integral coordinates. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeDfsControl NativeDfsControl.Files QuantumKernelRequest QuantumKernelPrime
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitBlocks.Boundary.Monomial
namespace M
abbrev U:=Batch.Measured.Source
def weighted (s:Bool) (i:Source):Batch.Measured.Weighted:=
  ⟨⟨B s i,edges s i,lefts s i,rights s i,i.source⟩,weights s i,by rw [sum_is_original];exact (small s i).le⟩
theorem candidates:∃A a:ℕ,∀(u:U) (q:ℕ),q<Batch.Measured.N u→
    (Batch.Measured.candidate ⟨u,q⟩).length≤A*((Batch.Measured.bare u).length+1)^a:=by
  obtain ⟨G,g,raw⟩:=Batch.Measured.formed.computes.size_bound
  have poly_:PolyBound (fun n=>G*(2*n+Batch.Measured.limit n+2)^g):=by
    unfold Batch.Measured.limit
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,a,pay⟩:=poly_;refine ⟨A,a,?_⟩
  intro u q hq
  let n:=(Batch.Measured.bare u).length
  have lim:Batch.Measured.N u≤Batch.Measured.limit n:=(Batch.Measured.scale_bounds u).2.2.1
  have l:(Batch.Measured.request ⟨u,q⟩).length+1≤2*n+Batch.Measured.limit n+2:=by
    rw [Batch.Measured.request,NativeDfsLeaf.Product.pair_size];change 2*n+(tally q).length+1+1≤_
    simp only [tally,List.length_replicate];omega
  exact (raw ⟨u,q⟩).trans ((Nat.mul_le_mul_left G (Nat.pow_le_pow_left l g)).trans (pay n))
end M

theorem whole (s:Bool):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀i:Source,
    let P:=C*(i.source.length+1)^e
    ∃t≤(2^(edges s i)+1)*P,FileCall.Returns Z o (Fields.word i.source) (Fields.word (answerFile s i)) t P:=by
  obtain ⟨D,d,F,f,primes⟩:=prime_physical s
  obtain ⟨E,a,J,j,batch_⟩:=Batch.Measured.complete D d
  obtain ⟨Z,o,A,b,outer_⟩:=original_call s E a
  obtain ⟨H,h,req⟩:=(outer s).computes.size_bound
  obtain ⟨K,k,cand⟩:=M.candidates
  let size_:=fun n=>H*(n+1)^h
  let L:=fun n=>F*(K*(size_ n+1)^k+1)^f
  let S:=fun n=>J*(size_ n+1)^j
  let V:=fun n=>A*(n+1)^b
  have poly_:PolyBound (fun n=>V n+S n+S n*L n+16*L n):=by
    unfold V S L size_
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=poly_
  refine ⟨Z,o,C,e,?_⟩
  intro i
  let n:=i.source.length;let u:=M.weighted s i
  let O:=2^(edges s i)+1;let P:=C*(n+1)^e
  have base_:(Batch.Measured.bare u.u).length≤size_ n:=req i
  have bk:J*((Batch.Measured.bare u.u).length+1)^j≤S n:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right base_ 1) _)
  have query_:∀q<Batch.Measured.N u.u,q.Prime→q≠2→∃t≤O*L n,FileCall.Returns D d
      (Fields.word (Batch.Measured.candidate ⟨u.u,q⟩)) (Fields.word (Batch.littleReply u.w q)) t (L n):=by
    intro q hq prime _
    let z:Job:=⟨i,q⟩
    have sz: (primeSource s z).length≤K*(size_ n+1)^k:=
      (cand u.u q hq).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right base_ 1) k))
    have charge:F*((primeSource s z).length+1)^f≤L n:=Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) f)
    obtain ⟨t,ct,ret⟩:=primes z prime
    exact ⟨t,ct.trans (Nat.mul_le_mul_left O charge),space_mono ret charge⟩
  obtain ⟨t,ct,ret⟩:=batch_ u (O*L n) (L n) query_
  have num:Batch.Measured.numeral u=integerAnswer s i:=congrArg (NativeCRTIntegerFile.file (B s i)) (sum_is_original s i)
  rw [num] at ret
  obtain ⟨v,hv,done_⟩:=outer_ i t _ ret
  have tb:=ct.trans (Nat.mul_le_mul_right (1+O*L n) bk)
  have cap:=pay n;change V n+S n+S n*L n+16*L n≤P at cap
  have base:V n+S n≤O*(V n+S n):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have limit_:O*((V n+S n)+S n*L n)≤O*P:=Nat.mul_le_mul_left O (by omega)
  have eq_:S n*(1+O*L n)=S n+O*(S n*L n):=by ring
  rw [eq_] at tb;rw [Nat.mul_add] at limit_
  change v≤V n+t at hv
  refine ⟨v,by change v≤O*P;omega,space_mono done_ ?_⟩
  change V n+(J*((Batch.Measured.bare u.u).length+1)^j+16*L n)≤P;omega
#print axioms whole
end Paper7.QuantumPrimeRoot
end
