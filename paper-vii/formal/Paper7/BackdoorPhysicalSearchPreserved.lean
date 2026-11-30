import Paper7.BackdoorPhysicalSearchSize

namespace Paper7.QuadraticVerifier.BackdoorCount.Combined
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages NativeDfsControl
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def Valid (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n):Prop:=
  (st.1=true ↔ ∃B:Support n,B⊆A ∧ B.card≤b ∧ Low L B) ∧ (st.1=true → st.2⊆A ∧ st.2.card≤b ∧ Low L st.2)

theorem searched:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ),
    let W:=C*(Explicit.Original.dimension L)^e;∃st:SearchState n,∃t,t≤3^(min b n)*W ∧ Valid L A b st ∧
      FileCall.Returns D o (Explicit.Original.input L A b) (Fields.word (Explicit.Original.record st)) t W:=by
  obtain ⟨P,h,F,e,go⟩:=Explicit.Original.search_file
  let G:=NativeDfsReplayExport.engine Explicit.Original.job Explicit.Original.srcLayout.live Explicit.Original.width
  refine ⟨LeafPorts.binary G P h,LeafPorts.output G P h,F,e,?_⟩;intro n r L A b
  obtain ⟨t,st,fee,run_,status,got⟩:=go L A b
  refine ⟨st,t,fee,⟨?_,?_⟩,LeafPorts.converted G P h _ _ _ _ run_⟩
  · apply status.trans;exact exists_congr fun B=>and_congr_right fun _=>and_congr_right fun _=>(Explicit.Original.branches L B).symm
  · intro yes;obtain ⟨a,c,gs⟩:=got yes;exact ⟨a,c,(Explicit.Original.branches L st.2).mpr gs⟩

theorem preserved:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ),
    let W:=C*(Explicit.Original.dimension L)^e;∃st:SearchState n,∃t,t≤3^(min b n)*W ∧ Valid L A b st ∧
      FileCall.Returns D o (Explicit.Original.input L A b) (enriched L A b st []) t W:=by
  obtain ⟨P,i,K,d,go⟩:=searched
  obtain ⟨Q,j,f,H,h,clock,ext⟩:=PairAppend.append_file (by decide:4≤252) 0
  let cost:=fun z=>K*(z+1)^d+H*(256*(z+1)^2)^h+16*(256*(z+1)^2+(z+1)+1)
  have pol:PolyBound cost:=by dsimp only [cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,price⟩:=pol
  let P':=PairMedia.pack P i;let i':=PairMedia.port P i
  refine ⟨call P' i' Q,Preparation.slot i' j,C,e,?_⟩;intro n r L A b
  let N:=n+r+(occurrences L).length;let x:=Explicit.Original.input L A b;let m:=3^(min b n);let W:=C*(N+1)^e
  let B:=K*(N+1)^d;let Z:=H*(256*(N+1)^2)^h;let cap:=256*(N+1)^2
  obtain ⟨st,t,ts,status,ran⟩:=go L A b
  let ans:=Explicit.Original.record st;let y:=Fields.word ans;let pair_:=paired x ans;let target:=enriched L A b st []
  have a:ans.length=n+1:=by simp only [ans,Explicit.Original.record,List.length_cons,Explicit.Original.allowed,List.length_ofFn]
  have yl:y.1=n+1:=a
  have formed:f pair_=target:=by
    have z:=ext (Explicit.Original.values n r (occurrences L).length (min b n)) (Explicit.Original.payload L A) ans [] rfl
    simpa only [target,enriched,marked,List.append_nil] using z
  have limits:=capacities L A b st
  obtain ⟨u,ut,post⟩:=clocked Q j f H h clock pair_ target N formed limits.2.1
  have norm:Fields.word (Counter.Tagged.pairWord (Fields.bits y) (Fields.bits x))=pair_:=by rw [show Fields.bits y=ans from Fields.bits_word _];rfl
  obtain ⟨v,vt,whole⟩:=FileCall.saved_pair P i x y t B ran
  rw [norm] at whole
  let f0:=PairMedia.fee y.1 x.1
  obtain ⟨z,zt,out⟩:=FileCall.executed P' i' Q j x pair_ target v u (max (3*x.1+5) B+f0) Z whole post
  have xl:x.1≤cap:=by have h:x.1+1≤cap:=limits.1;omega
  have nle:n≤N:=by dsimp [N];omega
  have fc:f0=5*(n+1)+2*x.1+6:=by change 5*y.1+2*x.1+6=_;rw [yl]
  have total:B+Z+16*(cap+(N+1)+1)≤W:=price N
  change t≤m*B at ts;change u≤Z at ut;change v≤3*x.1+5+1+t+1+f0 at vt
  have mpos:0<m:=pow_pos (by decide) _
  have scaled:=Nat.le_mul_of_pos_left (Z+16*(cap+(N+1)+1)) mpos
  have time:z≤m*(B+(Z+16*(cap+(N+1)+1))):=by rw [Nat.mul_add];omega
  have sp:max (max (3*x.1+5) B+f0) Z≤W:=by omega
  exact ⟨st,z,time.trans (Nat.mul_le_mul_left m (by omega :B+(Z+16*(cap+(N+1)+1))≤W)),status,Branches.State.wider sp out⟩

end Paper7.QuadraticVerifier.BackdoorCount.Combined
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.preserved

