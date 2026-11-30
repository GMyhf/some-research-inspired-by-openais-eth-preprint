import Paper7.NormalBarrierSparseLearnRoute
import Paper7.NormalBarrierSparseLearnSize
import Paper7.NormalBarrierSparseLearnTransition
import Paper7.BackdoorPhysicalCountBudget

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical CircuitEncoding NativeBinary NativeDfsControl NativeDfsControl.Exchange
open SparseRecognition (Support)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages QuadraticVerifier.BackdoorCount
open CapacityPatternsFinite (volume)
open scoped BigOperators

theorem all_input:∃M:Decider,∃o:Fin M.k,∃K e:ℕ,∀{w} (C:Circuit (Fin w)) (t k:ℕ),
    let N:=lengthBase C t k;let P:=K*(N+1)^e;let start:=firstCursor w t
    ∃l r,Path C k start l r ∧ r.length≤t ∧ ∃s≤volume w k*P,
      FileCall.Returns M o (Fields.word (state ⟨w,C,k,start⟩)) (Fields.word (found r)) s P:=by
  classical
  obtain ⟨D,a,A,i,one⟩:=actual_step
  obtain ⟨M,o,B,j,loop⟩:=Controller.original D a
  let sz:=fun n=>boundFile n;let room:=fun n=>A*(sz n+2)^i;let extra:=fun n=>Branches.overhead (sz n) (room n)
  let fixed:=fun n=>B*(sz n+sz n+1)^j
  let cost:=fun n=>(fixed n+extra n)+(n+1)*(n+3)*extra n
  have poly:PolyBound cost:=by
    dsimp only [cost,fixed,extra,sz,room,boundFile,Branches.overhead]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,price⟩:=poly;refine ⟨M,o,K,e,?_⟩
  intro w C t k
  let start:=firstCursor w t;let N:=lengthBase C t k;let P:=K*(N+1)^e;let V:=volume w k
  obtain ⟨l,r,path,len⟩:=finishes C k start
  obtain ⟨live,terms⟩:=chosen_bounds path (first_bound t w)
  let words:=page C k l r;let end_:=halted l;let A0:=room N;let L:=sz N
  have bounds (h:ℕ):(words h).length≤L:=by
    change (page C k l r h).length≤L;unfold page;cases eq:l[h]? with
    | none=>exact found_bound C t k r terms
    | some c=>exact state_bound C t k c (live c (List.mem_of_getElem? eq))
  have Vp:0<V:=(positive w k).trans_eq (visits ..)
  have step_ (h:ℕ) (small:h<l.length):∃u≤V*A0,FileCall.Returns D a (Fields.word (false::words h))
      (Fields.word (end_ (h+1)::words (h+1))) u A0:=by
    let c:=l[h];let q:Case:=⟨w,C,k,c⟩
    obtain ⟨u,fee,actual⟩:=one q
    have amt:(state q).length≤L:=state_bound C t k c (live c (List.getElem_mem ..))
    have capacity:A*((input q).length+1)^i≤A0:=by apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;change (state q).length+1+1≤L+2;omega
    have rk:volume w (radius q)≤V:=by
      by_cases eq:c.phase=.confirm
      · change volume w (if c.phase=.confirm then 0 else k)≤V;rw [if_pos eq];simpa only [volume,Nat.zero_add,Finset.sum_range_one,Nat.choose_zero_right] using Vp
      · change volume w (if c.phase=.confirm then 0 else k)≤V;rw [if_neg eq]
    have yes:=pages C k path
    have src:(false::words h)=input q:=by change false::page C k l r h=_;rw [page,List.getElem?_eq_getElem small];rfl
    have dst:output q=end_ (h+1)::words (h+1):=yes.2.2 h small
    rw [src,←dst];exact ⟨u,fee.trans (Nat.mul_le_mul rk capacity),NativeDfsControl.Files.space_mono actual capacity⟩
  let times:=fun h=>if hi:h<l.length then (step_ h hi).choose else 0
  have results (h:ℕ) (hi:h<l.length):times h≤V*A0 ∧ FileCall.Returns D a (Fields.word (false::words h))
      (Fields.word (end_ (h+1)::words (h+1))) (times h) A0:=by simpa only [times,dif_pos hi] using (step_ h hi).choose_spec
  have pos:0<l.length:=(List.getElem?_eq_some_iff.mp (entry path)).choose
  have real:Controller.Runs D a l.length words times (fun _=>A0) end_:=by
    refine ⟨decide_eq_false (by omega),decide_eq_true le_rfl,?_⟩;intro h hh;exact ⟨decide_eq_false (by omega),(results h hh).2⟩
  obtain ⟨u,clock,actual⟩:=loop _ _ _ _ _ real
  obtain ⟨time',space⟩:=Branches.aggregate words times (fun _=>V) l.length L A0 bounds (fun _ _=>Vp) (fun h hi=>(results h hi).1)
  have inClock:B*((words 0).length+(words l.length).length+1)^j≤fixed N:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;have s:=bounds 0;have y:=bounds l.length;omega
  have width:w≤N:=by change w≤(sourceFile C).length+w+t+k;omega
  have cap:t≤N:=by change t≤(sourceFile C).length+w+t+k;omega
  have length_:l.length≤(N+1)*(N+3):=by
    have remain:work start+1=(t+1)*(w+3):=by simp [start,firstCursor,fresh,work,Nat.succ_mul];omega
    exact len.trans (remain.trans_le (Nat.mul_le_mul (by omega) (by omega)))
  have upper:Controller.spent words times l.length≤V*((N+1)*(N+3)*extra N):=by
    have fac:(∑_i∈Finset.range l.length,V)=l.length*V:=by simp
    rw [fac] at time';apply time'.trans
    exact ((Nat.mul_le_mul_right (extra N) (Nat.mul_le_mul_right V length_)).trans_eq (by ac_rfl))
  have budget:cost N≤P:=price N
  have room_:max (B*((words 0).length+(words l.length).length+1)^j) (Controller.spaceAt words (fun _=>A0) l.length)≤P:=by
    apply le_trans _ budget;change _≤fixed N+extra N+_;change _≤extra N at space;omega
  have overhead:fixed N≤V*(fixed N+extra N):=(Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ Vp)
  have charged:u≤V*P:=by
    apply le_trans _ (Nat.mul_le_mul_left V budget)
    change _≤V*((fixed N+extra N)+_);rw [Nat.mul_add];omega
  have files:=pages C k path
  change FileCall.Returns M o (Fields.word (page C k l r 0)) (Fields.word (page C k l r l.length)) u _ at actual
  rw [files.1,files.2.1] at actual
  exact ⟨l,r,path,terms,u,charged,NativeDfsControl.Files.space_mono actual room_⟩

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.all_input

