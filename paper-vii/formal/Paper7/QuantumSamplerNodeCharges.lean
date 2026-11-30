import Paper7.QuantumSamplerTariff

/-! Separate the real deterministic marginal call from every cheaper
fair-bit update. The zero child depends only on the original circuit
and prefix. Its graph has at most twelve edges per two-wire gate. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumKernelRequest
open QuantumPrimeRoot CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def twoCost (i:Source):=2^(12*doubles i.gs)+1
theorem edge_count (i:Source):edges true i≤12*doubles i.gs:=by
  have h:opens i.gs i.J=(free i.gs i.J).card:=by rw [size_,Fintype.card_coe]
  have same:edges true i=wires i.gs i.J:=by
    change 4*stages i.gs+4*stages i.gs+(opens i.gs i.J+opens i.gs i.J)=8*stages i.gs+2*(free i.gs i.J).card;rw [h];omega
  rw [same];exact linear ..
theorem raw_charge (D:Decider) (d:Fin D.k) (A a:ℕ)
    (real:∀i:Source,let L:=A*(i.source.length+1)^a
      ∃t≤(2^(edges true i)+1)*L,FileCall.Returns D d (Fields.word i.source) (Fields.word (answerFile true i)) t L)
    (p:Packet):
    let z:=p.original;let W:=A*(4*(rawSize z+1)+1)^a
    ∃t≤twoCost z*W,∃w≤W,p.calls D d t w:=by
  apply raw_invoice D d A a _ p
  intro i
  obtain ⟨t,ht,done_⟩:=real i
  have bound:=Nat.add_le_add_right (Nat.pow_le_pow_right (by decide:0<2) (edge_count i)) 1
  exact ⟨t,ht.trans (Nat.mul_le_mul_right _ bound),done_⟩

theorem concrete:∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    (∀p:Packet,let L:=rawSize p.original;let P:=C*(L+p.depth+1)^e;let H:=twoCost p.original*(C*(L+1)^e)
      ∃t≤P+p.charge H,FileCall.Returns Z o (Fields.word p.file) (Fields.word p.out) t P) ∧
    ∀z:CircuitInput,let P:=C*(z.file.length+1)^e
      ∃t≤P,FileCall.Returns Z o (Fields.word (Envelope.first z).raw) (Fields.word (initFrame z).file) t P:=by
  obtain ⟨D,d,A,a,real⟩:=whole true
  apply priced_marginals D d A a
  intro i
  obtain ⟨t,ht,done_⟩:=real i
  have bound:=Nat.add_le_add_right (Nat.pow_le_pow_right (by decide:0<2) (edge_count i)) 1
  exact ⟨t,ht.trans (Nat.mul_le_mul_right _ bound),done_⟩

#print axioms concrete
end Paper7.QuantumSamplingBranch
end
