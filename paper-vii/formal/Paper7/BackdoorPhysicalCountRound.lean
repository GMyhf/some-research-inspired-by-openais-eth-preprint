import Paper7.BackdoorPhysicalCountRoundMaps

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches
open Explicit CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages NativeDfsControl RankReduction

def stateBits (L:BackdoorCount.Input n r) (B:Support n) (j:ℕ):List Bool:=Fields.bits (State.file L B j (tally L B j))
def stopped (B:Support n) (j:ℕ):Bool:=decide (j=2^B.card)
def rankAt (L:BackdoorCount.Input n r) (B:Support n) (j:ℕ):ℕ:=Physical.Relay.degreeRank (leaf L B (pick B j))

theorem round:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (B:Support n),
    Low L B→∀j<2^B.card,let W:=C*(n+r+(occurrences L).length+1)^e
    ∃t,t≤2^rankAt L B j*W ∧ FileCall.Returns D o (Fields.word (false::stateBits L B j)) (Fields.word (stopped B (j+1)::stateBits L B (j+1))) t W:=by
  obtain ⟨P,i,A,ea,issue⟩:=State.request_machine
  obtain ⟨Q,jj,H,eh,solve⟩:=LeafSource.Original.sparse_leaf
  obtain ⟨R,k,F,ef,finish⟩:=State.return_machine
  let cost:=fun N=>A*(N+1)^ea+H*(N+1)^eh+F*(N+1)^ef+64*(256*(N+1)^2+(N+1))
  have poly:PolyBound cost:=by dsimp only [cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,price⟩:=poly
  refine ⟨FileCall.continuation P i Q jj R,FileCall.endPort P i Q jj R k,C,e,?_⟩;intro n r L B valid j live
  let z:=pick B j;let s:=(occurrences L).length;let N:=n+r+s;let W:=C*(N+1)^e
  let a:=tally L B j;let b:=(fiber L B z).card;let d:=(Physical.Relay.residual (leaf L B z)).1+1
  let x:=State.prefixed L B j a;let y:=LeafSource.Original.source L B z;let ans:=BitStream.low d b [];let out:=State.nextFile L B j a b
  let W1:=A*(N+1)^ea;let W2:=H*(N+1)^eh;let W3:=F*(N+1)^ef;let m:=2^rankAt L B j;let core:=256*(N+1)^2
  have pos:0<m:=pow_pos (by decide) _
  have bnd:=leaf_width L B z (inside B j) valid
  have w:d≤n+1:=Nat.succ_le_succ bnd.2
  obtain ⟨p,pfee,req⟩:=issue L B j a
  obtain ⟨u,ufee,sol⟩:=solve L B z (inside B j) valid
  obtain ⟨h,hfee,post⟩:=finish L B j a b d live w bnd.1
  have pair_:State.paired L B j a ans=Fields.word (Counter.Tagged.pairWord (Fields.bits (Fields.word ans)) (Fields.bits x)):=by rw [Fields.bits_word];rfl
  change FileCall.Returns R k (State.paired L B j a ans) out h W3 at post;rw [pair_] at post
  obtain ⟨t,ht,work⟩:=FileCall.resumed P i Q jj R k x y (Fields.word ans) out p u h W1 W2 W3 req sol post
  have nle:n≤N:=by dsimp [N];omega
  have al:ans.length=d:=by simp [ans,BitStream.low_length]
  have lim:=State.upper L B j a ans (al.le.trans w)
  have xlen:x.1≤core:=by have hx:x.1+1≤core:=lim.2.1;omega
  have ansSize:(Fields.word ans).1=d:=al
  let f:=PairMedia.fee (Fields.word ans).1 x.1
  have fp:f=5*d+2*x.1+6:=by change 5*(Fields.word ans).1+2*x.1+6=_;rw [ansSize]
  have bound:W1+W2+W3+64*(core+(N+1))≤W:=price N
  change p≤W1 at pfee;change u≤m*W2 at ufee;change h≤W3 at hfee
  change t≤3*x.1+5+p+u+h+f+4 at ht
  have ext:3*x.1+5+p+h+f+4≤W1+W3+64*(core+(N+1)):=by omega
  have raise:=Nat.le_mul_of_pos_left (W1+W3+64*(core+(N+1))) pos
  have time:t≤m*(W2+(W1+W3+64*(core+(N+1)))):=by rw [Nat.mul_add];omega
  have space:max (max (3*x.1+5) (max W1 W2)+f) W3≤W:=by omega
  have end_:out=Fields.word (stopped B (j+1)::stateBits L B (j+1)):=by
    change Fields.word (decide (j+1=2^B.card)::Fields.bits (State.file L B (j+1) (a+b)))=_
    have step_:tally L B (j+1)=a+b:=Finset.sum_range_succ ..
    rw [←step_];rfl
  change FileCall.Returns _ _ x out t (max (max (3*x.1+5) (max W1 W2)+f) W3) at work
  rw [end_] at work
  exact ⟨t,time.trans (Nat.mul_le_mul_left _ (by omega :W2+(W1+W3+64*(core+(N+1)))≤W)),State.wider space work⟩

end Paper7.QuadraticVerifier.BackdoorCount.Branches
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.round

