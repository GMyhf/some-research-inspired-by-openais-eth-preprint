import Paper7.BackdoorPhysicalSearchCall
import Paper7.BackdoorPhysicalSearchPreserved

namespace Paper7.QuadraticVerifier.BackdoorCount.Combined
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages NativeDfsControl
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem computed:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n),
    (st.1=true → Low L st.2) → let W:=K*(Explicit.Original.dimension L)^e
    ∃t,t≤charge L st*W ∧ FileCall.Returns D o (enriched L A b st []) (Fields.word (response L st.1)) t W:=by
  obtain ⟨P,i,f,A,d,prep,forms⟩:=seed_printer
  obtain ⟨Q,j,B,k,run_⟩:=branch_callee
  obtain ⟨R,l,H,g,post⟩:=after_reply
  let cost:=fun N=>A*(256*(N+1)^2)^d+B*(N+1)^k+H*(N+1)^g+24*(256*(N+1)^2+(N+1)+1)
  have pol:PolyBound cost:=by dsimp only [cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,fee⟩:=pol
  refine ⟨FileCall.continuation P i Q j R,FileCall.endPort P i Q j R l,C,e,?_⟩;intro n r L allowed b st good
  let N:=n+r+(occurrences L).length;let core:=256*(N+1)^2;let W:=C*(N+1)^e
  let P0:=A*core^d;let Q0:=B*(N+1)^k;let R0:=H*(N+1)^g
  let x:=enriched L allowed b st [];let req:=request L st;let y:=Fields.word (reply L st.1);let out:=Fields.word (response L st.1)
  let m:=charge L st;let k0:=PairMedia.fee y.1 x.1
  have positive:0<m:=by unfold m charge;split <;> apply Branches.positive_mass
  have caps:=capacities L allowed b st;have xle:x.1+1≤core:=caps.2.2.1
  have max_:y.1≤n+1:=reply_length ..
  have nl:n≤N:=by dsimp only [N];omega
  obtain ⟨p,cp,req_⟩:=clocked P i f A d prep x req N (forms L allowed b st) xle
  obtain ⟨t,ct,sol⟩:=run_ L st good;obtain ⟨q,cq,ret⟩:=post L allowed b st
  have same:Fields.word (Counter.Tagged.pairWord (Fields.bits y) (Fields.bits x))=paired x (reply L st.1):=by rw [show Fields.bits y=reply L st.1 from Fields.bits_word _];rfl
  change FileCall.Returns R l (paired x (reply L st.1)) out q R0 at ret;rw [←same] at ret
  obtain ⟨s,cs,res⟩:=FileCall.resumed P i Q j R l x req y out p t q P0 Q0 R0 req_ sol ret
  have nums:k0=5*y.1+2*x.1+6:=rfl
  change s≤3*x.1+5+p+t+q+k0+4 at cs;change p≤P0 at cp;change t≤m*Q0 at ct;change q≤R0 at cq
  have available:P0+Q0+R0+24*(core+(N+1)+1)≤W:=fee N
  have raised:=Nat.le_mul_of_pos_left (P0+R0+24*(core+(N+1)+1)) positive
  have bound:s≤m*(Q0+(P0+R0+24*(core+(N+1)+1))):=by rw [Nat.mul_add];omega
  have area:max (max (3*x.1+5) (max P0 Q0)+k0) R0≤W:=by omega
  exact ⟨s,bound.trans (Nat.mul_le_mul_left m (by omega :Q0+(P0+R0+24*(core+(N+1)+1))≤W)),Branches.State.wider area res⟩

theorem original_count:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ),
    let W:=K*(Explicit.Original.dimension L)^e
    ∃st:SearchState n,∃t,Valid L A b st ∧ t≤(3^(min b n)+charge L st)*W ∧
      FileCall.Returns D o (Explicit.Original.input L A b) (Fields.word (response L st.1)) t W:=by
  obtain ⟨P,i,A,a,pre⟩:=preserved;obtain ⟨Q,j,B,d,post⟩:=computed
  let cost:=fun N=>A*(N+1)^a+B*(N+1)^d+1
  have pol:PolyBound cost:=by dsimp only [cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,fee⟩:=pol;refine ⟨call P i Q,Preparation.slot i j,C,e,?_⟩;intro n r L allowed b
  let N:=n+r+(occurrences L).length;let W:=C*(N+1)^e;let P0:=A*(N+1)^a;let Q0:=B*(N+1)^d
  obtain ⟨st,t,ct,valid,search⟩:=pre L allowed b;obtain ⟨u,cu,count⟩:=post L allowed b st (fun h=>(valid.2 h).2.2)
  let m:=3^(min b n);let g:=charge L st
  have pos:0<m:=pow_pos (by decide) _;have total:P0+Q0+1≤W:=fee N
  obtain ⟨v,cv,done_⟩:=FileCall.executed P i Q j _ _ _ t u P0 Q0 search count
  change t≤m*P0 at ct;change u≤g*Q0 at cu
  have al:t+1≤m*W:=by
    have h:=Nat.mul_le_mul_left m (by omega :P0+1≤W);rw [Nat.mul_add,Nat.mul_one] at h;omega
  have bl:u≤g*W:=cu.trans (Nat.mul_le_mul_left g (by omega :Q0≤W))
  have co:v≤(m+g)*W:=by rw [Nat.add_mul];omega
  exact ⟨st,v,valid,co,Branches.State.wider (by omega : max P0 Q0≤W) done_⟩

end Paper7.QuadraticVerifier.BackdoorCount.Combined
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.original_count

