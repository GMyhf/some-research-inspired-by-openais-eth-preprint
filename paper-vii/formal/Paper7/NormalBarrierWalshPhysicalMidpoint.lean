import Paper7.NormalBarrierWalshPhysicalArithmetic

/-! Locate the midpoint of two physical copies of an unmarked, even-length
digit stream. No length is loaded into the control. A half-speed right head
and a full-speed left head reach the midpoint and the end together, then
the left head returns to the physical origin, across the left blank. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Midpoint
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
inductive Phase | first | second | rewind | done_
  deriving DecidableEq
def ctrl:Alphabet Phase 2 where
  put |.first=>![false,false]|.second=>![true,false]|.rewind=>![false,true]|.done_=>![true,true]
  get v:=if v 1 then (if v 0 then .done_ else .rewind) else (if v 0 then .second else .first)
  exact x:=by cases x <;>rfl
def transition (m:Phase) (x:Digit) (_:Digit):Rule Phase Port:=
  match m with
  | .first=>if x.isSome then ⟨.second,2,1,none⟩ else ⟨.rewind,0,1,none⟩
  | .second=>⟨.first,2,2,none⟩
  | .rewind=>if x.isSome then ⟨.rewind,0,1,none⟩ else ⟨.done_,2,1,none⟩
  | .done_=>⟨.done_,1,1,none⟩
def code_:Schema Phase Digit Digit Port 2 4:=⟨ctrl,symbol,symbol,output,none,transition⟩
def done (m:Phase):Bool:=decide (m=Phase.done_)
def counter:=haltMachine code_ done

theorem forward (n:ℕ) (p q:ℤ) (f g:ℤ→Digit) (occupied:∀i<n,(f (p+2*(i:ℤ))).isSome=true):
    Runs code_ f g ⟨.first,p,q,[]⟩ (2*n) ⟨.first,p+2*n,q+n,[]⟩:=by
  induction n generalizing p q with
  | zero=>simp [Runs,run]
  | succ n ih=>
    have yes:(f p).isSome=true:=by simpa using occupied 0 (Nat.zero_lt_succ _)
    have a:Runs code_ f g ⟨.first,p,q,[]⟩ 1 ⟨.second,p+1,q,[]⟩:=by
      simpa [next,code_,transition,yes,displacement] using single code_ f g ⟨.first,p,q,[]⟩
    have b:Runs code_ f g ⟨.second,p+1,q,[]⟩ 1 ⟨.first,p+2,q+1,[]⟩:=by
      simpa [next,code_,transition,displacement,add_assoc] using single code_ f g ⟨.second,p+1,q,[]⟩
    have c:=ih (p+2) (q+1) (by intro i hi;have use:=occupied (i+1) (by omega);convert use using 3;push_cast;ring)
    have seq:=(a.chain code_ b).chain code_ c
    rw [show 1+1+2*n=2*(n+1) by omega,
      show p+2+2*(n:ℤ)=p+2*((n+1:ℕ):ℤ) by push_cast;ring,
      show q+1+(n:ℤ)=q+((n+1:ℕ):ℤ) by push_cast;ring] at seq
    exact seq

theorem back (n:ℕ) (p q:ℤ) (f g:ℤ→Digit) (occupied:∀i<n,(f (p-i)).isSome=true):
    Runs code_ f g ⟨.rewind,p,q,[]⟩ n ⟨.rewind,p-n,q,[]⟩:=by
  induction n generalizing p with
  | zero=>simp [Runs,run]
  | succ n ih=>
    have yes:(f p).isSome=true:=by simpa using occupied 0 (Nat.zero_lt_succ _)
    have a:Runs code_ f g ⟨.rewind,p,q,[]⟩ 1 ⟨.rewind,p-1,q,[]⟩:=by
      simpa [next,code_,transition,yes,displacement] using single code_ f g ⟨.rewind,p,q,[]⟩
    have b:=ih (p-1) (by intro i hi;have use:=occupied (i+1) (by omega);convert use using 3;push_cast;ring)
    have both:=a.chain code_ b
    rw [show 1+n=n+1 by omega,show p-1-(n:ℤ)=p-((n+1:ℕ):ℤ) by push_cast;ring] at both
    exact both

theorem physical (xs:List Digit) (n:ℕ) (length_:xs.length=2*n) (inhabited_:∀c∈xs,c.isSome=true):
    let f:=sym (none:Digit) xs;let out:=config code_ f f ⟨.done_,0,n,[]⟩
    run counter (config code_ f f ⟨.first,0,0,[]⟩) (4*n+2)=out ∧ counter.table[code (read out)]=none:=by
  let f:=sym (none:Digit) xs
  have at_ (p:ℤ) (pos:0≤p) (small:p<(xs.length:ℤ)):(f p).isSome=true:=by
    have le:p.toNat<xs.length:=by omega
    simp only [f,sym,if_neg (Int.not_lt.mpr pos),List.getElem?_eq_getElem le,Option.getD_some]
    exact inhabited_ _ (List.getElem_mem _)
  have run_:=forward n 0 0 f f (by intro i hi;apply at_ <;> omega)
  simp only [zero_add] at run_
  have end_:f (2*(n:ℤ))=none:=by simp [f,sym,List.getElem?_eq_none (show xs.length≤(2*(n:ℤ)).toNat by omega)]
  have start:Runs code_ f f ⟨.first,2*(n:ℤ),n,[]⟩ 1 ⟨.rewind,2*(n:ℤ)-1,n,[]⟩:=by
    simpa [next,code_,transition,end_,displacement] using single code_ f f ⟨.first,2*(n:ℤ),n,[]⟩
  have rewind:=back (2*n) (2*(n:ℤ)-1) n f f (by intro i hi;apply at_ <;>omega)
  have key:2*(n:ℤ)-1-((2*n:ℕ):ℤ)=-1:=by push_cast;ring
  rw [key] at rewind
  have edge:f (-1)=none:=by simp [f,sym]
  have finish:Runs code_ f f ⟨.rewind,-1,n,[]⟩ 1 ⟨.done_,0,n,[]⟩:=by
    simpa [next,code_,transition,edge,displacement] using single code_ f f ⟨.rewind,-1,n,[]⟩
  have result:=((run_.chain code_ start).chain code_ rewind).chain code_ finish
  have arithmetic:2*n+1+2*n+1=4*n+2:=by omega
  rw [arithmetic] at result
  refine ⟨?_,by rw [counter,halt_table];rfl⟩
  rw [counter,halt_run code_ done (by intro m a b h;cases m <;>simp_all [done,code_,transition])]
  exact result

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Midpoint
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Midpoint.physical

