import Paper7.BackdoorPhysicalCountBudget

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches
open Explicit CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl NativeDfsControl.Exchange
open RankReduction
open scoped BigOperators

def mass (L:BackdoorCount.Input n r) (B:Support n):ℕ:=∑z∈B.powerset,2^Physical.Relay.degreeRank (leaf L B z)

theorem positive_mass (L:BackdoorCount.Input n r) (B:Support n):0<mass L B:=by
  apply Finset.sum_pos
  · intro z _;exact pow_pos (by decide) _
  · exact ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

theorem enumerated:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (B:Support n),
    Low L B→let W:=C*(n+r+(occurrences L).length+1)^e
    ∃t,t≤mass L B*W ∧ FileCall.Returns D o (State.file L B 0 0)
      (Fields.word (BitStream.low (n+1) (accepted L).card [])) t W:=by
  classical
  obtain ⟨P,i,A,ea,step_⟩:=round
  obtain ⟨Q,j,H,eh,runs⟩:=Controller.original P i
  obtain ⟨R,k,g,F,ef,prints,file⟩:=State.sum_printer
  let sourceLen:=fun m:ℕ=>256*(m+1)^2
  let fees:=fun m:ℕ=>H*(sourceLen m+sourceLen m+1)^eh+overhead (sourceLen m) (A*(m+1)^ea)+F*(sourceLen m+1)^ef+2
  have fees_:PolyBound fees:=by
    dsimp only [fees,sourceLen,overhead];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=fees_
  refine ⟨call Q j R,Preparation.slot j k,C,e,?_⟩;intro n r L B low
  let h:=2^B.card;let N:=n+r+(occurrences L).length;let size:=sourceLen N;let base:=A*(N+1)^ea;let W:=C*(N+1)^e
  let bits:=stateBits L B;let tag:=stopped B;let scales:=fun j=>2^rankAt L B j
  have hpos:0<h:=pow_pos (by decide) _
  have runOne (j:ℕ) (yes:j<h):∃t,t≤scales j*base ∧ FileCall.Returns P i (Fields.word (false::bits j)) (Fields.word (tag (j+1)::bits (j+1))) t base:=step_ L B low j yes
  let time:=fun j=>if p:j<h then Classical.choose (runOne j p) else 0
  have one (j:ℕ) (hj:j<h):time j≤scales j*base ∧ FileCall.Returns P i (Fields.word (false::bits j)) (Fields.word (tag (j+1)::bits (j+1))) (time j) base:=by
    simpa only [time,dif_pos hj] using Classical.choose_spec (runOne j hj)
  have action:Controller.Runs P i h bits time (fun _=>base) tag:=by
    refine ⟨decide_eq_false hpos.ne,decide_eq_true rfl,?_⟩
    intro j hj;exact ⟨decide_eq_false hj.ne,(one j hj).2⟩
  have len (j:ℕ):(bits j).length≤size:=by
    have cap:=(State.upper L B j (tally L B j) [] (by simp)).1
    change (List.ofFn (State.file L B j (tally L B j)).2).length≤_;rw [List.length_ofFn]
    exact (Nat.le_add_right _ 1).trans cap
  have upper:=aggregate bits time scales h size base len (fun i _=>pow_pos (by decide) _) (fun j hj=>(one j hj).1)
  have sum_: (∑i∈Finset.range h,scales i)=mass L B:=total_fee L B
  rw [sum_] at upper
  let boot:=H*((bits 0).length+(bits h).length+1)^eh
  let init_:=H*(size+size+1)^eh;let charge:=overhead size base;let finish_:=F*(size+1)^ef
  have start:boot≤ init_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have a:=len 0;have b:=len h;omega) _)
  obtain ⟨t,time_,trace⟩:=runs h bits time (fun _=>base) tag action
  let last:=State.file L B h (tally L B h);let ans:=Fields.word (BitStream.low (n+1) (accepted L).card [])
  have final_:Fields.word (bits h)=last:=Fields.word_bits _
  have first:Fields.word (bits 0)=State.file L B 0 0:=by
    change Fields.word (Fields.bits (State.file L B 0 (tally L B 0)))=_;rw [Fields.word_bits];rfl
  rw [first,final_] at trace
  obtain ⟨u,hu,stop,home,bytes⟩:=prints last
  have file_:g last=ans:=(file L B h (tally L B h)).trans (congrArg (fun val=>Fields.word (BitStream.low (n+1) val [])) (total L B))
  have answer_:let Z:=WordSimulation.MultiTape.run R.machine (R.initial last) u
           R.stopped Z ∧ Z.head k=0 ∧ ∀z b,Z.tape k z b=Relativized.RawWriter.sourceCell ans z b:=by
    refine ⟨stop,home,?_⟩;intro z b;rw [←file_];exact bytes z b
  have sl:last.1≤size:=by have q:=len h;simpa only [bits,stateBits,Fields.bits,List.length_ofFn] using q
  have ufee:u≤finish_:=hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ sl) _))
  have go:=FileCall.from_clock R k last ans u answer_
  obtain ⟨t',all_,ok⟩:=FileCall.executed Q j R k (State.file L B 0 0) last ans t u (max boot (Controller.spaceAt bits (fun _=>base) h)) u trace go
  have bill:init_+charge+finish_+2≤W:=poly N
  have pos:=positive_mass L B
  have include_:=Nat.le_mul_of_pos_left (init_+finish_+2) pos
  have clock:t≤boot+Controller.spent bits time h:=time_
  have workSum:Controller.spent bits time h≤mass L B*charge:=upper.1
  have cnt:t'≤mass L B*(charge+(init_+finish_+2)):=by rw [Nat.mul_add];omega
  have memory:max (max boot (Controller.spaceAt bits (fun _=>base) h)) u≤W:=by have ub:Controller.spaceAt bits (fun _=>base) h≤charge:=upper.2;omega
  exact ⟨t',cnt.trans (Nat.mul_le_mul_left _ (by omega :charge+(init_+finish_+2)≤W)),State.wider memory ok⟩

end Paper7.QuadraticVerifier.BackdoorCount.Branches
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.enumerated

