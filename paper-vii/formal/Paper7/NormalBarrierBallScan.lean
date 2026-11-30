import Paper7.NormalBarrierBallRegister

namespace Paper7.NormalBarrier.LowWeight.Scan
open Physical WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open CapacityPatternsFinite (volume)

theorem evaluated (q:Family k) (ans b W D:Term k) (v:Fin k→ℕ) (init:ℤ→Bool) (f:List Bool→Bool)
    (rd:Reader q ans b W v init f) (m0:Mask (b.eval v) (W.eval v) init (List.replicate (W.eval v) false))
    (empty:init 1=false):
    let s:=states (W.eval v) (D.eval v);let old:=iterateRows ((code q ans b W D).rows v) init;let B:=volume (W.eval v) (D.eval v)
    (∀i (hi:i<s.length),Mask (b.eval v) (W.eval v) (old i) s[i]) ∧
      (∀i<B-1,old (i+1) 0=false) ∧ old B 0=true ∧ old B 1=s.any f:=by
  let w:=W.eval v;let d:=D.eval v;let a:=b.eval v;let s:=states w d;let rs:=(code q ans b W D).rows v
  let old:=iterateRows rs init;let B:=volume w d;let val_:=fun i=>(s.take i).any f
  have size_:s.length=B:=visits w d;have pos:0<s.length:=positive w d
  have step_ (j:ℕ) (hi:j<s.length) (held:Held a (old j) init) (bits:Mask a w (old j) s[j]) (acc:old j 1=val_ j):
      Held a (old (j+1)) init ∧ old (j+1) 1=val_ (j+1) ∧ old (j+1) 0= !s[j+1]?.isSome ∧
        ∀h:j+1<s.length,Mask a w (old (j+1)) s[j+1]:=by
    have h:=round_ q ans b W D v init (old j) f s[j] rd (width w d _ (List.getElem_mem ..)) held bits
    change Held a (old (j+1)) init ∧ Mask a w (old (j+1)) (target d s[j]) ∧
      old (j+1) 1=(old j 1 || f s[j]) ∧ old (j+1) 0=!(successor d s[j]).isSome at h
    have nx:successor d s[j]=s[j+1]?:=follows w d j hi
    refine ⟨h.1,?_,h.2.2.2.trans (congrArg (fun x:Option (List Bool)=> !x.isSome) nx),?_⟩
    · rw [h.2.2.1,acc];change _=(s.take (j+1)).any f
      rw [List.take_succ_eq_append_getElem hi,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
    · intro jh
      have result:target d s[j]=s[j+1]:=by rw [target,nx,List.getElem?_eq_getElem jh];rfl
      exact result ▸ h.2.1
  have frame (i:ℕ) (hi:i<s.length):Held a (old i) init ∧ Mask a w (old i) s[i] ∧ old i 1=val_ i:=by
    induction i with
    | zero=>
      have s0:s[0]=List.replicate w false:=by
        have eq:=start w d;change s[0]?=some _ at eq;rwa [List.getElem?_eq_getElem hi,Option.some.injEq] at eq
      rw [s0];exact ⟨fun _ _ _=>rfl,m0,empty⟩
    | succ i ih=>
      obtain ⟨hold,mask,value⟩:=ih (by omega)
      have out:=step_ i (by omega) hold mask value
      exact ⟨out.1,out.2.2.2 hi,out.2.1⟩
  have one (j:ℕ) (hj:j<s.length):old (j+1) 1=val_ (j+1) ∧ old (j+1) 0= !s[j+1]?.isSome:=by
    obtain ⟨h,b,e⟩:=frame j hj;have end_:=step_ j hj h b e;exact ⟨end_.2.1,end_.2.2.1⟩
  have p:B-1<s.length:=by omega
  have end_:=one (B-1) p;have index_:B-1+1=B:=by omega
  rw [index_] at end_
  have done_:old B 0=true:=by rw [end_.2,List.getElem?_eq_none size_.le];rfl
  have value:val_ B=s.any f:=by change (s.take B).any f=_;rw [←size_,List.take_length]
  refine ⟨fun i hi=>(frame i hi).2.1,fun i hi=>?_,done_,end_.1.trans value⟩
  change i<B-1 at hi
  change old (i+1) 0=false
  rw [(one i (by omega)).2,List.getElem?_eq_getElem (by omega:i+1<s.length)];rfl

end Paper7.NormalBarrier.LowWeight.Scan
#print axioms Paper7.NormalBarrier.LowWeight.Scan.evaluated

