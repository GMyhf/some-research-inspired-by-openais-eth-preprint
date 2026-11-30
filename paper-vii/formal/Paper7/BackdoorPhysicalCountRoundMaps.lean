import Paper7.BackdoorPhysicalCountFiles
import Paper7.BackdoorPhysicalCountOutput
import Paper7.NativeDfsSavedContinuation

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeDfsControl

theorem wider {D:Decider} {o:Fin D.k} {x y:ReductionLanguages.Input} {t W K:ℕ} (fit:W≤K) (ok:FileCall.Returns D o x y t W):
    FileCall.Returns D o x y t K:=by
  refine ⟨ok.1,ok.2.1,ok.2.2.1,?_⟩;intro i hi q;have old:=ok.2.2.2 i hi q
  have order:(W:ℤ)≤(K:ℤ):=by exact_mod_cast fit
  exact ⟨(neg_le_neg order).trans old.1,old.2.trans order⟩

theorem composed (P Q:Decider) (i:Fin P.k) (j:Fin Q.k) (f g:ReductionLanguages.Input→ReductionLanguages.Input) (A ea B eb:ℕ)
    (u:PrintsWithin P i f (fun m=>A*(m+1)^ea)) (v:PrintsWithin Q j g (fun m=>B*(m+1)^eb)):
    ∃C e:ℕ,∀(N:ℕ) (x:ReductionLanguages.Input),x.1+1≤256*(N+1)^2→(f x).1+1≤256*(N+1)^2→
      ∃t≤C*(N+1)^e,FileCall.Returns (call P i Q) (Preparation.slot i j) x (g (f x)) t (C*(N+1)^e):=by
  let fee:=fun n=>A*(256*(n+1)^2)^ea+B*(256*(n+1)^2)^eb+1
  have poly:PolyBound fee:=by dsimp only [fee];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,bound⟩:=poly;refine ⟨C,e,?_⟩;intro N x sx sy
  obtain ⟨a,ha,sp,hp,bp⟩:=u x;obtain ⟨b,hb,sq,hq,bq⟩:=v (f x)
  obtain ⟨t,ht,rn⟩:=FileCall.executed P i Q j x (f x) (g (f x)) a b a b
    (FileCall.from_clock P i x _ a ⟨sp,hp,bp⟩) (FileCall.from_clock Q j _ _ b ⟨sq,hq,bq⟩)
  have aa:=ha.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left sx ea))
  have bb:=hb.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left sy eb))
  have le:a+b+1≤C*(N+1)^e:=by apply le_trans _ (bound N);change _≤A*(256*(N+1)^2)^ea+B*(256*(N+1)^2)^eb+1;omega
  exact ⟨t,by omega,wider (by omega :max a b≤C*(N+1)^e) rn⟩

theorem request_machine:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ),
    let W:=C*(n+r+(occurrences L).length+1)^e
    ∃t≤W,FileCall.Returns D o (prefixed L B j val) (LeafSource.Original.source L B (pick B j)) t W:=by
  obtain ⟨P,i,f,A,ea,u,get⟩:=drop_header 1;obtain ⟨Q,h,g,H,eh,v,ask⟩:=printer
  obtain ⟨C,e,machine⟩:=composed P Q i h f g A ea H eh u v
  refine ⟨call P i Q,Preparation.slot i h,C,e,?_⟩;intro n r L B j val
  let x:=prefixed L B j val;let y:=file L B j val
  have input:f x=y:=(get [false] (Fields.bits y) rfl).trans (Fields.word_bits _)
  have lens:=upper L B j val [] (by simp)
  have rn:=machine (n+r+(occurrences L).length) x lens.2.1 (input ▸ lens.1)
  rw [input,ask] at rn;exact rn

theorem return_machine:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (B:Support n) (j val amount d:ℕ),
    j<2^B.card→d≤n+1→amount<2^d→let W:=C*(n+r+(occurrences L).length+1)^e;let ans:=BitStream.low d amount []
    ∃t≤W,FileCall.Returns D o (paired L B j val ans) (nextFile L B j val amount) t W:=by
  obtain ⟨P,i,f,A,ea,u,app⟩:=PairAppend.append_file (by decide:3≤252) 1;obtain ⟨Q,h,g,H,eh,v,put⟩:=return_printer
  obtain ⟨C,e,rn⟩:=composed P Q i h f g A ea H eh u v
  refine ⟨call P i Q,Preparation.slot i h,C,e,?_⟩;intro n r L B j val amount d active short fit
  let ans:=BitStream.low d amount [];let x:=paired L B j val ans;let y:=extended L B j val ans
  let vs:Fin 3→ℕ:=![n,r,(occurrences L).length];let bits:=payload L B j val
  have input:f x=y:=by
    have file_:=app vs bits ans [false] rfl
    change f (Fields.word (Counter.Tagged.pairWord ans (Fields.bits (Fields.word (false::Fields.bits (file L B j val))))))=y
    rw [Fields.bits_word];exact file_
  have len:ans.length=d:=by simp [ans,BitStream.low_length]
  have lens:=upper L B j val ans (len.le.trans short)
  have done_:=rn (n+r+(occurrences L).length) x lens.2.2.1 (input ▸ lens.2.2.2)
  rw [input] at done_;have out:g y=nextFile L B j val amount:=put L B j val amount d active short fit
  rw [out] at done_;exact done_

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.return_machine

