import Paper7.QuantumSamplerPacketPricing

/-! A caller may charge an actual deterministic marginal computation
by a function of the original two-wire gate count. The packet clock
charges that call only at a live fresh prefix. Random-bit steps retain
their original polynomial cost and workspace. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumCircuit QuantumKernelRequest QuantumPrimeRoot NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem charge_le (p:Packet) (a b:ℕ) (h:a≤b):p.charge a≤p.charge b:=by
  unfold Packet.charge;split <;>omega
theorem charge_self (p:Packet) (n:ℕ):p.charge n≤n:=by unfold Packet.charge;split <;>omega
class GateTariff where
  amount:ℕ→ℕ
instance (priority:=low) directTariff:GateTariff:=⟨fun G=>2^(12*G)+1⟩
def invoice [GateTariff] (i:Source):=GateTariff.amount (doubles i.gs)
theorem raw_invoice [GateTariff] (D:Decider) (d:Fin D.k) (A a:ℕ)
    (real:∀i:Source,let L:=A*(i.source.length+1)^a
      ∃t≤ invoice i*L,FileCall.Returns D d (Fields.word i.source) (Fields.word (answerFile true i)) t L)
    (p:Packet):
    let z:=p.original;let W:=A*(4*(rawSize z+1)+1)^a
    ∃t≤ invoice z*W,∃w≤W,p.calls D d t w:=by
  cases p with
  | coin u=>exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,trivial⟩
  | fresh_ f=>
    by_cases h:f.pre.length<f.i.n
    · let z:=f.node h;let j:=z.child.request
      obtain ⟨t,fee,ret⟩:=real j
      have w:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (child_size z) 1) a)
      exact ⟨t,fee.trans (Nat.mul_le_mul_left _ w),_,w,fun _=>ret⟩
    · exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,fun short=>False.elim (h short)⟩
theorem priced_marginals [GateTariff] (D:Decider) (d:Fin D.k) (A a:ℕ)
    (real:∀i:Source,let L:=A*(i.source.length+1)^a
      ∃t≤ invoice i*L,FileCall.Returns D d (Fields.word i.source) (Fields.word (answerFile true i)) t L):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    (∀p:Packet,let L:=rawSize p.original;let P:=C*(L+p.depth+1)^e;let H:=invoice p.original*(C*(L+1)^e)
      ∃t≤P+p.charge H,FileCall.Returns Z o (Fields.word p.file) (Fields.word p.out) t P) ∧
    ∀z:CircuitInput,let P:=C*(z.file.length+1)^e
      ∃t≤P,FileCall.Returns Z o (Fields.word (Envelope.first z).raw) (Fields.word (initFrame z).file) t P:=by
  obtain ⟨Z,o,B,b,step_,boot_⟩:=priced D d
  have poly_:PolyBound (fun n=>B*(n+1)^b+A*(4*(n+1)+1)^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=poly_;refine ⟨Z,o,C,e,?_,?_⟩
  · intro p
    let L:=rawSize p.original;let n:=L+p.depth;let P:=C*(n+1)^e;let H0:=A*(4*(L+1)+1)^a
    have total:=pay n;dsimp only at total
    have leL:L≤n:=Nat.le_add_right ..
    have local_:H0≤A*(4*(n+1)+1)^a:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) a)
    have base:=pay L;dsimp only at base
    have hcap:H0≤C*(L+1)^e:=by dsimp only [H0];omega
    obtain ⟨t,ht,w,hw,ok⟩:=raw_invoice D d A a real p
    obtain ⟨v,hv,ret⟩:=step_ p t w ok
    have billed:=charge_le p _ _ (ht.trans (Nat.mul_le_mul_left _ hcap))
    have within:=(charge_self p w).trans hw
    change p.charge w≤H0 at within
    change v≤B*(n+1)^b+p.charge t at hv
    refine ⟨v,by change v≤P+p.charge (invoice p.original*(C*(L+1)^e));dsimp only [P];omega,space_mono ret ?_⟩
    change B*(n+1)^b+p.charge w≤P;dsimp only [P];omega
  · intro z
    obtain ⟨t,time,run_⟩:=boot_ z
    have h:B*(z.file.length+1)^b≤C*(z.file.length+1)^e:=(Nat.le_add_right ..).trans (pay z.file.length)
    exact ⟨t,time.trans h,space_mono run_ h⟩
#print axioms priced_marginals
end Paper7.QuantumSamplingBranch
end
