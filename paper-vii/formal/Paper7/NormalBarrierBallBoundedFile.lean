import Paper7.NormalBarrierLowWeightOriginal

namespace Paper7.NormalBarrier.LowWeight.Scan
open Physical CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.BackdoorCount CircuitBlocks.Feedback WordSimulation.MultiTape CounterCode.Stmt.Emitter
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open CapacityPatternsFinite (volume)

theorem radius_file (F:Family 3) (result:{w:ℕ}→Circuit (Fin w)→ℕ→Bool)
    (passes:∀{w} (C:Circuit (Fin w)) (d:ℕ),
      let s:=iterateRows (F.rows (params C d)) (initial C);let B:=volume w d
      (∀i<B-1,s (i+1) 0=false) ∧ s B 0=true ∧ s B 1=result C d):
    ∃M:Decider,∃o:Fin M.k,∃K e:ℕ,∀{w} (C:Circuit (Fin w)) (d:ℕ),d≤w →
      let W:=K*(Raw.cost C+1)^e
      ∃t,t≤volume w d*W ∧ NativeDfsControl.FileCall.Returns M o (Fields.word (Raw.bare C d)) (Fields.word [result C d]) t W:=by
  obtain ⟨P,a,A,i,front⟩:=Raw.printer
  let one:Term 3:=.constant 1
  obtain ⟨B,j,run_⟩:=Search.after_print [false,false] F (.var 0) one one
  let E:=NativeDfsReplayExport.engine F one one
  let base:=fun n:ℕ=>A*(n+1)^i;let price:=fun n=>2*(B*(base n+1)^j)
  have poly:PolyBound price:=by
    dsimp only [price,base];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,limit⟩:=poly
  refine ⟨LeafPorts.binary E P a,LeafPorts.output E P a,K,e,?_⟩;intro w C d small
  let n:=Raw.cost C;let b:=volume w d;let x:=Fields.word (Raw.bare C d);let v:=params C d
  let room:=B*(base n+1)^j;let old:=iterateRows (F.rows v) (initial C)
  obtain ⟨fits,prep⟩:=front C d small
  obtain ⟨again,last_,value⟩:=passes C d
  have pos:0<b:=(positive w d).trans_eq (visits w d)
  have idx:b-1+1=b:=by omega
  have last:old (b-1+1) 0=true:=by rw [idx];exact last_
  obtain ⟨t,time_,file_⟩:=run_ P a x v (sourceFile C) (base n) (b-1) fits rfl prep (seeded C).2.2.1 again last
  change NativeDfsReplayExport.Saved F one one P a x t room (view (old (b-1+1)) 1 1) at file_
  have out:view (old (b-1+1)) 1 1=[result C d]:=by rw [idx];exact congrArg (·::[]) value
  rw [out] at file_
  have raw:=LeafPorts.converted E P a x t room [result C d] file_
  have budget:2*room≤K*(n+1)^e:=limit n
  have count:b-1+2≤b*2:=by omega
  have clock:t≤(b-1+2)*room:=time_
  refine ⟨t,?_,Branches.State.wider (by omega:room≤K*(n+1)^e) raw⟩
  exact clock.trans ((Nat.mul_le_mul_right room count).trans ((Nat.mul_assoc b 2 room) ▸ Nat.mul_le_mul_left b budget))

end Paper7.NormalBarrier.LowWeight.Scan
#print axioms Paper7.NormalBarrier.LowWeight.Scan.radius_file

