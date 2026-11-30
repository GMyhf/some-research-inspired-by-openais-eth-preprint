import Paper7.NormalBarrierLowWeightRawRequest
import Paper7.BackdoorPhysicalOrdinaryReturn
import Paper7.BackdoorPhysicalCountRoundMaps

noncomputable section
namespace Paper7.NormalBarrier.LowWeight.Physical.Raw
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.BackdoorCount CircuitBlocks.Feedback WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CapacityPatternsFinite (volume)

theorem original_file:∃M:Decider,∃o:Fin M.k,∃K e:ℕ,∀{w:ℕ} (C:Circuit (Fin w)) (d:ℕ),d≤w→
    let N:=cost C;let W:=K*(N+1)^e
    ∃t,t≤volume w d*W ∧ NativeDfsControl.FileCall.Returns M o (Fields.word (bare C d)) (Fields.word [answer C d]) t W:=by
  obtain ⟨P,a,A,i,front⟩:=printer
  let one:Term 3:=.constant 1
  obtain ⟨B,j,run_⟩:=Search.after_print [false,false] job (.var 0) one one
  let E:=NativeDfsReplayExport.engine job one one
  let sourcePrice:=fun n:ℕ=>A*(n+1)^i
  let price:=fun n=>2*(B*(sourcePrice n+1)^j)
  have poly:PolyBound price:=by
    dsimp only [price,sourcePrice];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,limit⟩:=poly
  refine ⟨LeafPorts.binary E P a,LeafPorts.output E P a,K,e,?_⟩
  intro w C d small
  let n:=cost C;let b:=volume w d;let x:=Fields.word (bare C d);let v:=params C d
  let room:=B*(sourcePrice n+1)^j
  obtain ⟨fits,prep⟩:=front C d small
  obtain ⟨clear,again,last_,value⟩:=enumerated C d
  have pos:0<b:=(positive w d).trans_eq (visits w d)
  have idx:b-1+1=b:=by omega
  have last:flow C d (b-1+1) 0=true:=by rw [idx];exact last_
  obtain ⟨t,time_,file_⟩:=run_ P a x v (sourceFile C) (sourcePrice n) (b-1) fits rfl prep clear again last
  change NativeDfsReplayExport.Saved job one one P a x t room (view (flow C d (b-1+1)) 1 1) at file_
  have out:view (flow C d (b-1+1)) 1 1=[answer C d]:=by rw [idx];exact congrArg (·::[]) value
  rw [out] at file_
  have raw:=LeafPorts.converted E P a x t room [answer C d] file_
  have budget:2*room≤K*(n+1)^e:=limit n
  have count:b-1+2≤b*2:=by omega
  have clock:t≤(b-1+2)*room:=time_
  refine ⟨t,?_,Branches.State.wider (by omega:room≤K*(n+1)^e) raw⟩
  exact clock.trans ((Nat.mul_le_mul_right room count).trans ((Nat.mul_assoc b 2 room) ▸ Nat.mul_le_mul_left b budget))

theorem circuit_size (C:Circuit (Fin w)):cost C+1≤32*(w+C.gates+1)^2:=by
  let n:=w+C.gates+1;let B:=Code.width w C.gates
  have lb:=Nat.log2_le_self (w+C.gates+2)
  have b:B≤n+2:=by dsimp [B,Code.width,n];omega
  have s:(Code.write C).length=C.gates*(6+2*B)+4*B+1:=Code.size C
  have g_:C.gates≤n:=by dsimp [n];omega
  have h:=Nat.mul_le_mul g_ (show 6+2*B≤6+2*(n+2) by omega)
  have pos:0<n:=by dsimp [n];omega
  have ws:w≤n:=by dsimp [n];omega
  change w+(Code.write C).length+1≤32*n^2;rw [s];nlinarith [Nat.mul_le_mul pos pos,Nat.le_mul_self n]

theorem promised_sat:∃M:Decider,∃o:Fin M.k,∃K e:ℕ,∀{w:ℕ} (C:Circuit (Fin w)) (d:ℕ),d≤w→promised C d→
    let W:=K*(w+C.gates+1)^e
    ∃t:ℕ,∃b:Bool,t≤volume w d*W ∧ NativeDfsControl.FileCall.Returns M o (Fields.word (bare C d)) (Fields.word [b]) t W ∧
      (b=true ↔ ∃x:Fin w→Bool,C.eval x=true):=by
  obtain ⟨M,o,K,e,machine⟩:=original_file
  refine ⟨M,o,K*32^e,2*e,?_⟩;intro w C d hd deg
  let n:=w+C.gates+1
  have fee:K*(cost C+1)^e≤(K*32^e)*n^(2*e):=by
    have bound:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (circuit_size C) e)
    rw [Nat.mul_pow,←Nat.pow_mul] at bound
    exact bound.trans_eq (Nat.mul_assoc ..).symm
  obtain ⟨t,ht,run_⟩:=machine C d hd
  exact ⟨t,answer C d,ht.trans (Nat.mul_le_mul_left _ fee),Branches.State.wider fee run_,exact_degree C d deg⟩

end Paper7.NormalBarrier.LowWeight.Physical.Raw
#print axioms Paper7.NormalBarrier.LowWeight.Physical.Raw.original_file
#print axioms Paper7.NormalBarrier.LowWeight.Physical.Raw.promised_sat

