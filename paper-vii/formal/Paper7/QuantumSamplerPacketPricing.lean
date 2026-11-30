import Paper7.QuantumSamplerPacketSize

/-! The growing comparison prefix appears only in the ordinary parsing
and arithmetic cost. The full marginal evaluator runs once per fresh
nonterminal packet, with a separate bound for its actual work tapes. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files QuantumMassStage QuantumKernelRequest QuantumSurd QuantumDyadic
open QuantumPrimeRoot CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem saved (d:Decision) (z:Live):(QuantumSamplingBranch.result d z).length≤160*(rawSize z.i+z.bits.length+1):=by
  have next_ (b:Bool):(advanced b z).length≤50*(rawSize z.i+1):=by
    let f:Frame:=⟨z.i,z.pre++[b],by have short:=z.short;simp;omega⟩
    exact node_size f
  cases d with
  | zero=>change (advanced false z).length≤_;have h:=next_ false;omega
  | one=>change (advanced true z).length≤_;have h:=next_ true;omega
  | more=>have h:=live_size z;change z.file.length+3≤_;omega

theorem outbound (p:Packet):p.out.length≤330*(rawSize p.original+p.depth+1):=by
  cases p with
  | fresh_ f=>
    change f.out.length≤330*(rawSize f.i+0+1)
    by_cases short:f.pre.length<f.i.n
    · rw [Frame.out,dif_pos short]
      let z:=f.node short
      have h:=saved (decision z.live) z.live
      change (QuantumSamplingBranch.result (decision z.live) z.live).length≤160*(rawSize f.i+0+1) at h
      exact h.trans (Nat.mul_le_mul_right _ (by decide))
    · have h: f.pre.length≤rawSize f.i:=f.within.trans (inputs f.i).1
      rw [Frame.out,dif_neg short];change f.pre.length+2≤_;omega
  | coin v=>
    let z:=addCoin v.1 v.2
    have h:=saved (decision z) z
    change (QuantumSamplingBranch.result (decision z) z).length≤330*(rawSize v.2.i+v.2.bits.length+1)
    change (QuantumSamplingBranch.result (decision z) z).length≤160*(rawSize v.2.i+(v.2.bits++[v.1]).length+1) at h
    simp only [List.length_append,List.length_singleton] at h;omega

theorem scale_:∃C e:ℕ,∀p:Packet,p.scale≤C*(rawSize p.original+p.depth+1)^e:=by
  obtain ⟨A,a,ret⟩:=returned_size
  have poly_:PolyBound (fun n=>160*(n+1)+A*(n+1)^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=poly_;refine ⟨C,e,?_⟩;intro p
  let n:=rawSize p.original+p.depth
  have small:p.answerLen≤A*(n+1)^a:=by
    cases p with
    | coin=>exact Nat.zero_le _
    | fresh_ f=>
      by_cases h:f.pre.length<f.i.n
      · simpa only [Packet.answerLen,dif_pos h] using ret (f.node h)
      · simp only [Packet.answerLen,dif_neg h,Nat.zero_le]
  have room:=original_size p
  exact (Nat.add_le_add room small).trans (pay n)

theorem priced (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    (∀(p:Packet) (t W:ℕ),p.calls D d t W→let P:=C*(rawSize p.original+p.depth+1)^e
      ∃u≤P+p.charge t,FileCall.Returns Z o (Fields.word p.file) (Fields.word p.out) u (P+p.charge W)) ∧
    ∀z:CircuitInput,let P:=C*(z.file.length+1)^e
      ∃u≤P,FileCall.Returns Z o (Fields.word (Envelope.first z).raw) (Fields.word (initFrame z).file) u P:=by
  obtain ⟨M,m,A,a,old⟩:=ordinary D d
  obtain ⟨Z,o,B,b,added⟩:=accept_start M m
  obtain ⟨H,h,size⟩:=scale_
  let fee:=fun n=>A*(H*(n+1)^h+1)^a+B*(160*(n+1)+4)^b
  have growth:PolyBound fee:=by
    unfold fee
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=growth
  refine ⟨Z,o,C,e,?_,?_⟩
  · intro p t W ok
    let n:=rawSize p.original+p.depth;let F:=A*(p.scale+1)^a;let G:=B*(p.file.length+1)^b
    obtain ⟨v,ht,run_⟩:=old p t W ok
    obtain ⟨u,hu,out⟩:=added (.later p) v (F+p.charge W) run_
    have x:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (size p) 1) a)
    have len:p.file.length≤160*(n+1):=original_size p
    have y:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show p.file.length+1≤160*(n+1)+4 by omega) b)
    have cap:F+G≤C*(n+1)^e:=(Nat.add_le_add x y).trans (pay n)
    change v≤F+p.charge t at ht;change u≤G+v at hu
    refine ⟨u,by change u≤C*(n+1)^e+p.charge t;omega,space_mono out ?_⟩
    change G+(F+p.charge W)≤C*(n+1)^e+p.charge W;omega
  · intro z
    obtain ⟨t,ht,ret⟩:=added (.first z) 0 0 trivial
    let n:=z.file.length;let F:=B*(n+4)^b
    have x:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show n+4≤160*(n+1)+4 by omega) b)
    have bounds:=pay n;change A*_+B*_≤C*(n+1)^e at bounds
    have cap:F≤C*(n+1)^e:=by dsimp only [F];omega
    change t≤F+0 at ht
    exact ⟨t,(by change t≤C*(n+1)^e;omega),space_mono ret (by change F+0≤C*(n+1)^e;omega)⟩
#print axioms priced
end Paper7.QuantumSamplingBranch
end
