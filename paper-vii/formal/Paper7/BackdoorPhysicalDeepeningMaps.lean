import Paper7.BackdoorPhysicalDeepeningFile

namespace Paper7.QuadraticVerifier.BackdoorCount.Deepening
open Explicit Combined NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized NativeDfsControl ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem lengths (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (ok:Bool):
    let x:=state L A j;let ans:=response L ok;let N:=Explicit.Original.dimension L
    x.1+1≤256*N^2 ∧ (paired x ans).1+1≤256*N^2 ∧ (joined L A j ok).1+1≤256*N^2 ∧ ans.length≤n+2:=by
  let u:=Explicit.Original.input L A j;let x:=state L A j;let ans:=response L ok;let N:=Explicit.Original.dimension L
  have a:ans.length≤n+2:=by cases ok <;>simp [ans,response,answer,BitStream.low_length]
  have ul:u.1+1≤80*N^2:=Explicit.Original.file_bound L A j
  have xl:x.1=u.1+1:=by change (false::Fields.bits u).length=_;simp only [List.length_cons,Fields.bits,List.length_ofFn]
  have p:(paired x ans).1=2*ans.length+1+x.1:=pair_length ..
  have e:(joined L A j ok).1=u.1+8*ans.length:=added_length .. 
  have fit:n+1≤N:=by change n+1≤n+r+(occurrences L).length+1;omega
  have sq:N≤N^2:=by rw [pow_two];simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (by omega :1≤N)
  change x.1+1≤256*N^2 ∧ (paired x ans).1+1≤256*N^2 ∧ (joined L A j ok).1+1≤256*N^2 ∧ ans.length≤n+2;omega

theorem callback:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (ok:Bool),
    j≤n → let W:=C*(Explicit.Original.dimension L)^e
    ∃t≤W,FileCall.Returns D o (paired (state L A j) (response L ok)) (Fields.word (nextBits L A j ok)) t W:=by
  obtain ⟨P,i,f,H,h,clock,app⟩:=PairAppend.append_file (by decide:4≤252) 1
  obtain ⟨Q,b,g,B,k,cost,result⟩:=after_printer
  obtain ⟨C,e,run_⟩:=Branches.State.composed P Q i b f g H h B k clock cost
  refine ⟨call P i Q,Preparation.slot i b,C,e,?_⟩;intro n r L A j ok lim
  let x:=state L A j;let ans:=response L ok;let y:=joined L A j ok
  have z:f (paired x ans)=y:=by
    change f (Fields.word (Counter.Tagged.pairWord ans (Fields.bits (Fields.word (false::Fields.bits (Explicit.Original.input L A j))))))=y
    rw [Fields.bits_word];exact app _ _ ans [false] rfl
  have l:=lengths L A j ok
  have h:=run_ (n+r+(occurrences L).length) (paired x ans) l.2.1 (z ▸ l.2.2.1)
  rw [z,show g y=Fields.word (nextBits L A j ok) from result L A j ok lim] at h;exact h

theorem step:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ),j≤n→
    let W:=C*(Explicit.Original.dimension L)^e
    ∃st:SearchState n,∃t,Valid L A j st ∧ t≤(3^j+charge L st)*W ∧
      FileCall.Returns D o (state L A j) (Fields.word (nextBits L A j st.1)) t W:=by
  obtain ⟨P,i,f,F,h,clock,req⟩:=Branches.State.drop_header 1
  obtain ⟨Q,o,B,k,solve⟩:=Combined.original_count
  obtain ⟨R,b,T,d,resume⟩:=callback
  let fee:=fun N=>F*(256*(N+1)^2)^h+B*(N+1)^k+T*(N+1)^d+32*(256*(N+1)^2+(N+1)+1)
  have pol:PolyBound fee:=by dsimp only [fee];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,price⟩:=pol
  refine ⟨FileCall.continuation P i Q o R,FileCall.endPort P i Q o R b,C,e,?_⟩;intro n r L A j limit
  let N:=n+r+(occurrences L).length;let core:=256*(N+1)^2;let W:=C*(N+1)^e
  let P0:=F*core^h;let Q0:=B*(N+1)^k;let R0:=T*(N+1)^d
  let x:=state L A j;let q:=Explicit.Original.input L A j
  obtain ⟨st,t,valid,clock_,branch⟩:=solve L A j
  let ans:=response L st.1;let y:=Fields.word ans;let out:=Fields.word (nextBits L A j st.1);let factor:=3^j+charge L st
  have caps:=lengths L A j st.1
  have req_:f x=q:=(req [false] (Fields.bits q) rfl).trans (Fields.word_bits q)
  obtain ⟨p,cp,pre⟩:=clocked P i f F h clock x q N req_ caps.1
  obtain ⟨v,cv,post⟩:=resume L A j st.1 limit
  have eq:Fields.word (Counter.Tagged.pairWord (Fields.bits y) (Fields.bits x))=paired x ans:=by rw [show Fields.bits y=ans from Fields.bits_word _];rfl
  change FileCall.Returns R b (paired x ans) out v R0 at post;rw [←eq] at post
  obtain ⟨u,cu,run_⟩:=FileCall.resumed P i Q o R b x q y out p t v P0 Q0 R0 pre branch post
  have small:x.1+1≤core:=caps.1;have al:y.1≤n+2:=caps.2.2.2;have nle:n≤N:=by dsimp [N];omega
  have tm:t≤factor*Q0:=by simpa only [Nat.min_eq_left limit] using clock_
  have pos:0<factor:=by have pw:0<3^j:=pow_pos (by decide) _;dsimp only [factor];omega
  let extra:=PairMedia.fee y.1 x.1;have fc:extra=5*y.1+2*x.1+6:=rfl
  change u≤3*x.1+5+p+t+v+extra+4 at cu;change v≤R0 at cv;change p≤P0 at cp
  have total:P0+Q0+R0+32*(core+(N+1)+1)≤W:=price N
  have more:=Nat.le_mul_of_pos_left (P0+R0+32*(core+(N+1)+1)) pos
  have dt:u≤factor*(Q0+(P0+R0+32*(core+(N+1)+1))):=by rw [Nat.mul_add];omega
  have space:max (max (3*x.1+5) (max P0 Q0)+extra) R0≤W:=by omega
  exact ⟨st,u,valid,dt.trans (Nat.mul_le_mul_left factor (by omega :Q0+(P0+R0+32*(core+(N+1)+1))≤W)),Branches.State.wider space run_⟩

end Paper7.QuadraticVerifier.BackdoorCount.Deepening
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Deepening.step

