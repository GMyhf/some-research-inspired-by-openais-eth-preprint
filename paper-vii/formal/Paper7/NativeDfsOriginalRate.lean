import Paper7.NativeDfsOriginalMeter
import Paper7.NativeDfsStackRate
import Paper7.NativeDfsOriginalDomain
/-! Sharp ordinary-machine form of the contraction bound at the raw
seven-field interface. Every reached position on every physical tape
is covered by the workspace term, independently of the elapsed
exponential time. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile
open Control Meter Storage CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem timed (D:Decider) (d:Fin D.k) (C c:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e K:ℕ,∀(h:Direct.Problem) (T W:ℕ),
    RootBounds h.g C→h.g.p≤c*(h.g.s+1)→h.valid D d T W→
    let P:=A*(h.source.length+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(T+1:ℕ)*Rate.gain K h.g.s h.g.delta ∧
      FileCall.Returns Z o (Fields.word h.source) (Fields.word h.answer) t (P+4096*W):=by
  obtain ⟨node,K,A,e,tree⟩:=metered D d C c
  obtain ⟨S,i,B,b,ordinary⟩:=Meter.physical node
  have boot:Prints Direct.Problem.source (fun h=>wrap .node h.g.start.source):=
    wrapped .node (OriginalGraph.boot.reindex Direct.Problem.g)
  obtain ⟨Z,o,J,j,end_⟩:=callback boot Direct.Problem.exported S i
  let mass:=fun N=>A*(N+1)^e
  let logic:=fun N=>B*((N+1)*(2*mass N+2)+1)^b
  let shell:=fun N=>J*(N+mass N+1)^j
  have p_:PolyBound (fun N=>shell N+2*(logic N+28*mass N)+shell N+logic N+16*mass N):=by
    dsimp only [shell,logic,mass]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨F,f,pay⟩:=p_
  refine ⟨Z,o,F,f,2*K+Rate.localFactor C c,?_⟩;intro h T W root cap valid
  let N:=h.source.length;let P:=mass N;let s:=h.g.s;let δ:=h.g.delta;let lg:=(s/δ).log2
  let n:=Rate.clock K s lg 0;let J_:=Rate.localFactor C c;let X:=Rate.localTime P T J_ s δ
  obtain ⟨out,ev⟩:=tree h T W root cap valid
  obtain ⟨u,ut,go⟩:=ordinary ev out
  let inner:=B*((h.g.E+1)*(2*P+2)+1)^b
  let extra:=J*(N+h.out.length+1)^j
  obtain ⟨t,ht,ret⟩:=end_ h u _ go
  have size:h.g.E≤N:=(root_fields h.g).2.2.1
  have bound:inner≤logic N:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right size 1)) 1) b)
  have outside:extra≤shell N:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left out N) 1) j)
  change u≤(n+1)*(inner+28*X) at ut
  change t≤extra+u at ht
  have clk:=Rate.stack_total (P:=P) (T:=T) (count:=Rate.root_clock K s δ root.positive (root.positive.trans_le root.degreeSize))
    (local_:=Rate.local_le P T J_ s δ) (ut.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)))
    (ht.trans (Nat.add_le_add_right outside u))
  have p:=pay N
  change shell N+2*(logic N+28*P)+shell N+logic N+16*P≤F*(N+1)^f at p
  have covered:shell N+2*(logic N+28*P)≤F*(N+1)^f:=by omega
  refine ⟨t,clk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr covered) (Nat.cast_nonneg _))
    (zero_le_one.trans (Rate.gain_one ..))),?_⟩
  apply space_mono ret
  change extra+(inner+16*(P+256*W))≤F*(N+1)^f+4096*W
  omega

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.timed
