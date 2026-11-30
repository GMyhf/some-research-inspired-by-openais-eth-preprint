import Paper7.QuantumSamplerBoundedRun

/-! The original gate bytes determine the initial mass and all frame
bytes by an actual polynomial-time ordinary calculation. This charge
includes the ready-tag scan before the first original marginal. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitLanguages.Preparation.Scratch.Map
def BootBudget (D:Decider) (o:Fin D.k) (C e:ℕ):Prop:=
  ∀z:CircuitInput,let P:=C*(z.file.length+1)^e
    ∃u≤P,FileCall.Returns D o (Fields.word (Envelope.first z).raw) (Fields.word (initFrame z).file) u P
def openFee (C e n:ℕ):=120*(n+2+50*(2*n+1)+1)+28*(C*(n+1)^e)+2
theorem source_sizes (z:CircuitInput):z.n≤z.file.length ∧ rawSize z.original=z.file.length+z.n:=by
  change z.n≤(NativeDfsControl.Files.pair (List.ofFn z.x) (z.gs.flatMap QuantumCircuitFile.record)).length ∧
    (QuantumCircuitFile.write z.gs z.x (fun _=>false)).length=(NativeDfsControl.Files.pair (List.ofFn z.x) (z.gs.flatMap QuantumCircuitFile.record)).length+z.n
  rw [QuantumSamplingPrefix.format];simp only [NativeDfsLeaf.Product.pair_size,List.length_ofFn,List.length_append];omega
theorem opened (D:Decider) (o:Fin D.k) (C e:ℕ) (boot_:BootBudget D o C e) (w:ℕ→Bool) (z:CircuitInput):
    ∃c,Sufficient D o w (originalState D o z) (homeState D o c (.fresh_ (initFrame z)) 0)
      (openFee C e z.file.length) (openFee C e z.file.length):=by
  let n:=z.file.length;let f:=initFrame z;let q:=Packet.fresh_ f
  let x:=true::false::z.file
  obtain ⟨t,ht,ret⟩:=boot_ z
  obtain ⟨v,hv,c,used,arrive⟩:=QuantumFairPhysical.callback D o (fun _=>false) 0 w x q.body false t (C*(n+1)^e) ret
  obtain ⟨u,hu,initial⟩:=entry D o z w
  have home_ (i:Fin (size_ D.k)):(originalState D o z).head i=0:=rfl
  have before:=zero_stays (fair D o) w (originalState D o z) u home_
  let F:=openFee C e n
  have size_:=source_sizes z
  have sourceBy:rawSize z.original≤2*n:=by dsimp only [n];omega
  have big:=node_size f
  change q.body.length+1≤50*(rawSize z.original+1) at big
  have len:x.length=n+2:=rfl
  have qt:q.body.length≤50*(2*n+1):=by omega
  have pay:=fee_bound x q.body t
  have space:=room_bound x q.body (C*(n+1)^e);rw [len] at pay space
  have cost:u+v≤F:=by dsimp only [F,openFee];change t≤C*(n+1)^e at ht;omega
  have small:max u (room x q.body (C*(n+1)^e))≤F:=by dsimp only [F,openFee];omega
  refine ⟨c,u+v,cost,?_,?_⟩
  · exact stays_mono (joined _ _ _ _ _ _ _ _ initial before used) small
  · rw [split,initial];exact arrive
#print axioms opened
end Paper7.QuantumSamplingBranch
end
