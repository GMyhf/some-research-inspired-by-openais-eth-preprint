import Paper7.NormalBarrierSparseLearnBareSetup
import Paper7.NormalBarrierSparseLearnMachine
import Paper7.NormalBarrierSparseLearnInvariant

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner
open CircuitEncoding LowWeight LowWeight.Physical NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
open CapacityPatternsFinite (volume)
theorem original:∃M:Decider,∃o:Fin M.k,∃K e:ℕ,∀{w} (C:Circuit (Fin w)) (t:ℕ),
    let k:=min w (Nat.log 2 t);let P:=K*(w+(Code.write C).length+t+1)^e
    ∃r:List (SparseRecognition.Support w),r.length≤t ∧ ((sourceTerms C).card≤t → r.Nodup ∧ r.toFinset=sourceTerms C) ∧
      ∃s≤volume w k*P,FileCall.Returns M o (Fields.word (SparseBudget.source C t)) (Fields.word (found r)) s P:=by
  obtain ⟨D,a,A,i,prepared⟩:=Loader.setup
  obtain ⟨Q,b,B,j,learner⟩:=all_input
  let cost:=fun n:ℕ=>A*(n+1)^i+1+B*(8*(n+2))^j
  have poly:PolyBound cost:=by
    dsimp only [cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,paid⟩:=poly;refine ⟨call D a Q,Preparation.slot a b,K,e,?_⟩
  intro w C t
  let p:Loader.Original:=⟨w,C,t⟩;let k:=SparsePhysical.radius w t;let n:=Loader.measure p
  let x:=Fields.word (SparseBudget.source C t);let y:=Fields.word (state (Loader.start p));let V:=volume w k
  obtain ⟨u,uh,yes,head,file⟩:=prepared p
  have first:=FileCall.from_clock D a x y u ⟨yes,head,file⟩
  obtain ⟨l,r,path,cap,v,vh,sol⟩:=learner C t k
  have wide:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Loader.extents p).2.2.2.2 j)
  let S:=B*(8*(n+2))^j
  have second:FileCall.Returns Q b y (Fields.word (found r)) v S:=space_mono sol wide
  obtain ⟨z,elapsed,returns⟩:=FileCall.executed D a Q b x y _ u v u S first second
  have vp:0<V:=(positive w k).trans_eq (visits ..)
  have W:=paid n
  have space:max u S≤K*(n+1)^e:=by apply le_trans _ W;change u≤A*(n+1)^i at uh;dsimp [cost,S];omega
  have before:u+1≤V*(A*(n+1)^i+1):=(Nat.succ_le_succ uh).trans (Nat.le_mul_of_pos_left _ vp)
  have after_:v≤V*S:=vh.trans (Nat.mul_le_mul_left V wide)
  have time_:z≤V*(K*(n+1)^e):=by
    apply le_trans _ (Nat.mul_le_mul_left V W);change z≤V*(A*(n+1)^i+1+S);rw [Nat.mul_add];omega
  exact ⟨r,cap,fun promised=>recovered promised path,z,time_,space_mono returns space⟩

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.original
