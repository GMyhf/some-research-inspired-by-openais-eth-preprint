import Paper7.NativeMersenneAggregationFile

/-! Every numerical parameter of the matching probe is recovered from
the explicit edge count and the original starting precision. These
identities also bound the candidate loops and exact word length. -/
namespace Paper7.NativeMersenne.Scale

def limit (M p:ℕ):ℕ:=p*2+128*(M+1)^2+10

theorem height_exact (s:ℕ):height s*u s=3*edges s:=by
  have ep:2*(s+4)≤rootLog s:=by
    have g:=growth s;change 2*(s+4)≤131072*(sq s)^2;nlinarith
  have dv:u s∣edges s:=by
    change (2^(s+4):ℕ)^2∣2^(rootLog s);rw [←pow_mul,Nat.mul_comm (s+4) 2];exact pow_dvd_pow (2:ℕ) ep
  obtain ⟨v,hv⟩:=dv
  have p:0<u s:=by unfold u sq;positivity
  have form:3*edges s+u s-1=(u s-1)+(u s)*(3*v):=by
    rw [hv,show 3*(u s*v)=u s*(3*v) by ring];omega
  unfold height;rw [form,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (by omega),Nat.zero_add,hv];ring

theorem root_sizes (s p:ℕ):
    let M:=edges s;let U:=limit M p
    M<U ∧ M.size=65536*a s+1 ∧ 0<a s ∧ 2^(a s-1)=side s/2 ∧
    a s<U ∧ side s≤M ∧ allPackets s≤M ∧ height s≤3*M ∧
    width s p<U ∧ 2*width s p≤U ∧ 6*M=a s*height s:=by
  have side_le:side s≤edges s:=by
    unfold side edges;apply Nat.pow_le_pow_right (by decide:1≤2)
    change 2*u s≤131072*u s;omega
  have one:0<side s:=Nat.two_pow_pos _
  have num:allPackets s≤edges s:=by
    rw [←(counts s).2];simpa only [Nat.mul_one] using Nat.mul_le_mul_left (allPackets s) one
  have e:=height_exact s
  have u_:0<u s:=by unfold u sq;positivity
  have ht:height s≤3*edges s:=by have ht_:=Nat.mul_le_mul_left (height s) u_;omega
  have pa:=pos_a s
  have half:2^(a s-1)=side s/2:=by
    have l:a s-1+1=a s:=by omega
    rw [side,←l,pow_succ,Nat.mul_div_cancel _ (by decide:0<2),l]
  have aa:a s≤edges s:=(Nat.lt_two_pow_self).le.trans side_le
  have W:width s p≤p+32*(edges s)^2+8*edges s:=by
    have hs:=Nat.mul_le_mul ht side_le
    have az:=Nat.mul_le_mul_left (edges s) aa;unfold width;nlinarith only [hs,az]
  dsimp only
  refine ⟨?_,?_,pa,half,?_,side_le,num,ht,?_,?_,?_⟩
  · unfold limit;nlinarith
  · rw [edges,Nat.size_pow];change 131072*u s+1=65536*(2*u s)+1;ring
  · unfold limit;nlinarith
  · unfold limit;nlinarith
  · unfold limit;nlinarith
  · rw [a];nlinarith only [e]

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.root_sizes
