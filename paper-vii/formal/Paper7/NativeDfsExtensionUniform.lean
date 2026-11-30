import Paper7.NativeDfsExtensionProgram
import Paper7.NativeDfsExtensionSelected
import Paper7.NativeDfsStackRate
/-! The fixed ordinary machine reads the original graph and the single
modulus that was preprocessed for it. It emits every coordinate of the
unprojected contraction, with the original exponent and polynomial space. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Request where
  graph : OriginalGraph
  data_ : Input graph
abbrev Request.file (q:Request):=q.data_.source
abbrev Request.inside (q:Request):=wrap .node (Files.pair q.data_.profile.bytes q.graph.start.source)
abbrev Request.out (q:Request):=data q.data_.profile.toProfile (NativeNetwork.contraction q.data_.problem)
theorem boot : Prints Request.file Request.inside :=
  wrapped .node ((copy Request.file).first.both ((copy Request.file).second.then_ (OriginalGraph.boot.reindex Request.graph)))
theorem timed (D:Decider) (d:Fin D.k) (C c:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e K:ℕ,∀(h:Request) (T W:ℕ),
    History.RootBounds h.graph C→h.graph.p≤c*(h.graph.s+1)→h.data_.valid D d T W→
    let P:=A*(h.file.length+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(T+1:ℕ)*Rate.gain K h.graph.s h.graph.delta ∧
      FileCall.Returns Z o (Fields.word h.file) (Fields.word h.out) t (P+4096*W):=by
  obtain ⟨node,K,A,e,tree⟩:=metered D d C c
  obtain ⟨S,i,B,b,ordinary⟩:=Controller.physical Physical.program node
  obtain ⟨Z,o,J,j,end_⟩:=forward boot S i
  let mass:=fun N=>A*(N+1)^e
  let logic:=fun N=>B*((N+1)*(2*mass N+2)+1)^b
  let shell:=fun N=>J*(N+1)^j+1
  have p_:PolyBound (fun N=>shell N+2*(logic N+28*mass N)+shell N+logic N+16*mass N):=by
    dsimp only [shell,logic,mass]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨F,f,pay⟩:=p_
  refine ⟨Z,o,F,f,2*K+Rate.localFactor C c,?_⟩;intro h T W root cap valid
  let g:=h.graph;let N:=h.file.length;let P:=mass N;let s:=g.s;let δ:=g.delta;let lg:=(s/δ).log2
  let n:=Rate.clock K s lg 0;let J_:=Rate.localFactor C c;let X:=Rate.localTime P T J_ s δ
  obtain ⟨out,ev⟩:=tree h.data_ T W root cap valid
  obtain ⟨u,ut,go⟩:=ordinary ev out
  rw [h.data_.initial_file,h.data_.start_return] at go
  let inner:=B*((g.E+1)*(2*P+2)+1)^b
  obtain ⟨t,ht,ret⟩:=end_ h (Fields.word h.out) u _ go
  have size:g.E≤N:=(Storage.root_fields g).2.2.1.trans (root_components h.data_).1
  have bound:inner≤logic N:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right size 1)) 1) b)
  change u≤(n+1)*(inner+28*X) at ut
  change t≤shell N+u at ht
  have clk:=Rate.stack_total (P:=P) (T:=T) (count:=Rate.root_clock K s δ root.positive (root.positive.trans_le root.degreeSize))
    (local_:=Rate.local_le P T J_ s δ) (ut.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _))) ht
  have p:=pay N
  change shell N+2*(logic N+28*P)+shell N+logic N+16*P≤F*(N+1)^f at p
  have covered:shell N+2*(logic N+28*P)≤F*(N+1)^f:=by omega
  refine ⟨t,clk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr covered) (Nat.cast_nonneg _))
    (zero_le_one.trans (Rate.gain_one ..))),?_⟩
  apply space_mono ret
  change max (J*(N+1)^j) (inner+16*(P+256*W))≤F*(N+1)^f+4096*W
  unfold shell at p;omega

def Request.original (g:OriginalGraph) (w:ℕ)
    (entries:Fin (g.V+g.H)→Files.Word→Fin (originalProfile g.s w).e→FinitePrecision.Word g.p):Request:=
  ⟨g,⟨originalProfile g.s w,entries,mesh_capacity g.s w⟩⟩
theorem original_width (g:OriginalGraph) (w:ℕ) (entries):
    (Request.original g w entries).out.length=NormalBarrier.FieldParameters.degree g.s w*g.p:=by
  rw [←exact_degree g.s w]
  exact bit_length ..
end Paper7.NativeDfsExtension
