import Paper7.NormalBarrierModulusPhysicalRequests
/-! For one outer candidate the physical inner scan uses 2^(floor(k/2))
polynomial-time rounds. The next candidate and retained word never require
more than polynomial space in the degree, at any clock of this worker. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

theorem worker:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀x:Job,
    let P:=K*(x.k+1)^e
    ∃u≤2^(x.k/2)*P,FileCall.Returns D o (Fields.word (src x)) (Fields.word (result x)) u P:=by
  obtain ⟨A,a,sz⟩:=request.computes.size_bound
  obtain ⟨D,o,K,d,run_⟩:=Counter.ordinary
  obtain ⟨Z,z,B,b,call⟩:=callback request resume_ D o
  have poly_:PolyBound (fun k=>B*(3*k+4)^b+K*(A*(3*k+3)^a+1)^d):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨L,e,P_⟩:=poly_;refine ⟨Z,z,L,e,?_⟩;intro x
  let H:=x.k/2;let n:=(src x).length;let m:=(ask x).1;let inner:=K*(m+1)^d;let outer:=B*(n+2)^b;let P:=L*(x.k+1)^e
  have nle:n≤3*x.k+2:=by change (false::state x.k x.j).length≤_;rw [List.length_cons];have:=state_size x.k x.j;omega
  have msz:=sz x
  simp only [Fields.bits,List.length_ofFn] at msz
  have size_:m≤A*(3*x.k+3)^a:=msz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change n+1≤_;omega) _))
  have sum_:outer+inner≤P:=(Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega:n+2≤3*x.k+4) _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ size_) _))).trans (P_ x.k)
  obtain ⟨i,clk,h⟩:=run_ (digits x.k x.j) H
  have start:FileCall.Returns D o (Fields.word (Fields.bits (ask x))) (Fields.word (answer x)) i inner:=by
    rw [Fields.word_bits];exact h
  obtain ⟨u,cu,ok⟩:=call x i inner start
  have cap:u≤outer+i:=cu
  have upper:=Nat.add_le_add_left clk outer
  have fee:u≤2^H*P:=calc
    u≤outer+(2^H)*inner:=cap.trans upper
    _≤2^H*outer+2^H*inner:=Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
    _≤2^H*P:=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ sum_
  exact ⟨u,fee,space_mono ok sum_⟩
end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search.worker

