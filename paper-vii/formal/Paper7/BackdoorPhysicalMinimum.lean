import Paper7.BackdoorPhysicalDeepeningOrder

namespace Paper7.QuadraticVerifier.BackdoorCount.Deepening
open Explicit Combined CircuitLanguages CircuitLanguages.Preparation NativeDfsControl NativeDfsControl.Exchange ReductionLanguages
open scoped BigOperators

theorem minimum_file:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n),
    let h:=height L A;let W:=K*(Explicit.Original.dimension L)^e
    ∃st:SearchState n,∃t,Valid L A h st ∧ (st.1=true ↔ ∃B:Support n,B⊆A ∧ Low L B) ∧
      (st.1=true → st.2.card=h) ∧ t≤(3^h+charge L st)*W ∧
      FileCall.Returns D o (Explicit.Original.input L A 0) (Fields.word (response L st.1)) t W:=by
  classical
  obtain ⟨P,i,F,d,one⟩:=step
  obtain ⟨Q,o,H,k,all_⟩:=Controller.original P i
  let cap:=fun N=>256*(N+1)^2
  let fee:=fun N=>H*(cap N+cap N+1)^k+3*Branches.overhead (cap N) (F*(N+1)^d)
  have poly:PolyBound fee:=by dsimp only [fee,cap,Branches.overhead];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,bound⟩:=poly;refine ⟨Q,o,K,e,?_⟩;intro n r L A
  let h:=height L A;let N:=n+r+(occurrences L).length;let base:=F*(N+1)^d;let size:=cap N;let W:=K*(N+1)^e
  have ht:h≤n:=height_le L A
  have source (j:ℕ) (active:j≤h):∃st:SearchState n,∃t,Valid L A j st ∧ t≤(3^j+charge L st)*base ∧
      FileCall.Returns P i (state L A j) (Fields.word (nextBits L A j st.1)) t base:=one L A j (active.trans ht)
  let st:=fun j=>if p:j≤h then (source j p).choose else (false,∅)
  let time:=fun j=>if p:j≤h then (source j p).choose_spec.choose else 0
  have facts (j:ℕ) (hj:j≤h):Valid L A j (st j) ∧ time j≤(3^j+charge L (st j))*base ∧
       FileCall.Returns P i (state L A j) (Fields.word (nextBits L A j (st j).1)) (time j) base:=by
    simpa only [st,time,dif_pos hj] using (source j hj).choose_spec.choose_spec
  let states:=words L A h (st h).1;let flags:=stop h;let factors:=fun j=>3^j+charge L (st j);let weight_:=3^h+charge L (st h)
  have valid (j:ℕ) (hj:j≤h):Valid L A j (st j):=(facts j hj).1
  have run_:Controller.Runs P i (h+1) states time (fun _=>base) flags:=by
    refine ⟨decide_eq_false (Nat.not_lt_zero _),decide_eq_true (Nat.lt_succ_self h),?_⟩;intro j hj;have active:j≤h:=Nat.le_of_lt_succ hj
    refine ⟨decide_eq_false (Nat.not_lt_of_ge active),?_⟩
    have x:state L A j=Fields.word (false::states j):=by simp only [state,states,words,if_pos active]
    have y:=transition L A st j valid active
    have now:nextBits L A j (st j).1=flags (j+1)::states (j+1):=y
    have action:=(facts j active).2.2;rw [x,now] at action;exact action
  have lengths_:∀j,(states j).length≤size:=fun j=>words_len L A h j (st h).1
  have positive (j:ℕ):0<factors j:=by have p:0<3^j:=pow_pos (by decide) _;dsimp only [factors];omega
  have aggregate:=Branches.aggregate states time factors (h+1) size base lengths_ (fun j _=>positive j) (fun j hj=>(facts j (Nat.le_of_lt_succ hj)).2.1)
  let clock:=H*((states 0).length+(states (h+1)).length+1)^k;let initialFee:=H*(size+size+1)^k;let overhead:=Branches.overhead size base
  have init:clock≤ initialFee:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have x:=lengths_ 0;have y:=lengths_ (h+1);omega) _)
  have coeff:(∑j∈Finset.range (h+1),factors j)≤3*weight_:=weight L A st valid
  have sumTime:Controller.spent states time (h+1)≤weight_*(3*overhead):=aggregate.1.trans ((Nat.mul_le_mul_right overhead coeff).trans_eq (by ac_rfl))
  have sumSpace:Controller.spaceAt states (fun _=>base) (h+1)≤overhead:=aggregate.2
  obtain ⟨t,dt,runAll⟩:=all_ (h+1) states time (fun _=>base) flags run_
  have price:initialFee+3*overhead≤W:=bound N
  have pos:0<weight_:=positive h;have fixed:=Nat.le_mul_of_pos_left initialFee pos
  change t≤clock+Controller.spent states time (h+1) at dt
  have budget:t≤weight_*(initialFee+3*overhead):=by rw [Nat.mul_add];omega
  have src:Fields.word (states 0)=Explicit.Original.input L A 0:=by simp only [states,words,Nat.zero_le,if_true,Fields.word_bits]
  have dst:Fields.word (states (h+1))=Fields.word (response L (st h).1):=by simp only [states,words,Nat.not_succ_le_self,if_false]
  rw [src,dst] at runAll
  have zero:=final_status L A (st h) (valid h le_rfl)
  exact ⟨st h,t,valid h le_rfl,zero.1,fun success=>(zero.2 success).1,
    budget.trans (Nat.mul_le_mul_left weight_ price),Branches.State.wider (by omega :max clock (Controller.spaceAt states (fun _=>base) (h+1))≤W) runAll⟩

end Paper7.QuadraticVerifier.BackdoorCount.Deepening
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Deepening.minimum_file

