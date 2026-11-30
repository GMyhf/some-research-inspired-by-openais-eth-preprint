import Paper7.NormalBarrierLowWeightInformation
import Paper7.NormalBarrierLowWeightRound
import Paper7.QuadraticVerifierPhysicalReplayCycles

namespace Paper7.NormalBarrier.LowWeight.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open CircuitEncoding NativeBinary QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open CapacityPatternsFinite (volume)

def params (C:Circuit (Fin w)) (d:ℕ):Fin 3→ℕ:=![(sourceFile C).length,w,d]
def job:Family 3:=round (.var 0) (.var 1) (.var 2)
def initial (C:Circuit (Fin w)):=memory (false::false::sourceFile C)
def flow (C:Circuit (Fin w)) (d:ℕ):=iterateRows (job.rows (params C d)) (initial C)
def seen (C:Circuit (Fin w)) (d i:ℕ):=((states w d).take i).any (fun xs=>C.eval (inputs w xs))

theorem seeded (C:Circuit (Fin w)):CodeReady C (initial C) ∧ MaskReady C (initial C) (List.replicate w false) ∧
    initial C 0=false ∧ initial C 1=false:=by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro i hi;let L:=sourceFile C
    have eq:2+i=i+1+1:=by omega
    change memory (false::false::L) (2+i:ℕ)=bit L i
    change i<L.length at hi
    rw [eq]
    have h_:i+1+1<(false::false::L).length:=by simp only [List.length_cons];omega
    rw [memory_at (false::false::L) ⟨_,h_⟩]
    simp only [List.get_eq_getElem,List.getElem_cons_succ,bit,List.getElem?_eq_getElem hi,Option.getD_some]
  · intro i _
    apply Eq.trans (memory_blank _ _ (Or.inr (by simp;omega)))
    exact (bit_clear ..).symm

theorem successor_frame (C:Circuit (Fin w)) (d i:ℕ) (hi:i<(states w d).length)
    (code:CodeReady C (flow C d i)) (mask:MaskReady C (flow C d i) (states w d)[i]) (acc:flow C d i 1=seen C d i):
    CodeReady C (flow C d (i+1)) ∧ flow C d (i+1) 1=seen C d (i+1) ∧
      flow C d (i+1) 0=!(states w d)[i+1]?.isSome ∧
      ∀h:i+1<(states w d).length,MaskReady C (flow C d (i+1)) (states w d)[i+1]:=by
  let ls:=states w d
  have arg:=ran (.var 0) (.var 1) (.var 2) (params C d) C (flow C d i) ls[i] rfl rfl
    (width w d _ (List.getElem_mem ..)) code mask
  change CodeReady C (flow C d (i+1)) ∧ MaskReady C (flow C d (i+1)) (target d ls[i]) ∧
    flow C d (i+1) 1=(flow C d i 1 || C.eval (inputs w ls[i])) ∧
    flow C d (i+1) 0=!(successor d ls[i]).isSome at arg
  have next_:successor d ls[i]=ls[i+1]?:=follows w d i hi
  refine ⟨arg.1,?_,arg.2.2.2.trans (congrArg (fun q:Option (List Bool)=> !q.isSome) next_),?_⟩
  · rw [arg.2.2.1,acc,seen,seen,List.take_succ_eq_append_getElem hi,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
  · intro j
    have eq:target d ls[i]=ls[i+1]:=by rw [target,next_,List.getElem?_eq_getElem j];rfl
    exact eq ▸ arg.2.1

theorem frame (C:Circuit (Fin w)) (d i:ℕ) (hi:i<(states w d).length):
    CodeReady C (flow C d i) ∧ MaskReady C (flow C d i) (states w d)[i] ∧ flow C d i 1=seen C d i:=by
  induction i with
  | zero=>
    obtain ⟨code,mask,_,acc⟩:=seeded C
    have head: (states w d)[0]=List.replicate w false:=by
      have eq:=start w d
      rwa [List.getElem?_eq_getElem hi,Option.some.injEq] at eq
    rw [head];exact ⟨code,mask,acc⟩
  | succ i ih=>
    have hi':i<(states w d).length:=by omega
    obtain ⟨code,mask,acc⟩:=ih hi'
    obtain ⟨file,result,_,next_⟩:=successor_frame C d i hi' code mask acc
    exact ⟨file,next_ hi,result⟩

theorem enumerated (C:Circuit (Fin w)) (d:ℕ):
    let B:=volume w d
    initial C 0=false ∧ (∀j<B-1,flow C d (j+1) 0=false) ∧ flow C d B 0=true ∧
      flow C d B 1=answer C d:=by
  let s:=states w d
  have pos:0<s.length:=positive w d
  have B:s.length=volume w d:=visits w d
  have get (i:ℕ) (hi:i<s.length):flow C d (i+1) 1=seen C d (i+1) ∧ flow C d (i+1) 0= !s[i+1]?.isSome:=by
    obtain ⟨a,b,c⟩:=frame C d i hi
    have h:=successor_frame C d i hi a b c
    exact ⟨h.2.1,h.2.2.1⟩
  rcases eq:s.length with _|p
  · omega
  · have more (i:ℕ) (hi:i<p):flow C d (i+1) 0=false:=by
      rw [(get i (by omega)).2,List.getElem?_eq_getElem (by omega:i+1<s.length)];rfl
    have last_:=get p (by omega)
    have done_:flow C d (p+1) 0=true:=by rw [last_.2,List.getElem?_eq_none (by omega:s.length ≤ p+1)];rfl
    have all_:seen C d (p+1)=answer C d:=by
      change (s.take (p+1)).any _=s.any _;rw [←eq,List.take_length]
    dsimp only;rw [←B,eq]
    exact ⟨(seeded C).2.2.1,fun j hj=>more j (by omega),done_,last_.1.trans all_⟩

end Paper7.NormalBarrier.LowWeight.Physical
#print axioms Paper7.NormalBarrier.LowWeight.Physical.enumerated

