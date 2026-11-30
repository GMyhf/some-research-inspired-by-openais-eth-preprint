import Paper7.WilliamsIKWReconstructCost
import Paper7.WilliamsIKWPrimes

noncomputable section
namespace Paper7.WilliamsIKW.Reconstruction
open CircuitEncoding Extension
theorem recovered (collapse:smallCircuits):∃K d:ℕ,∀(m Q N D:ℕ) (_:0<m) (prime:Q.Prime),
    letI:Fact Q.Prime:=⟨prime⟩
    ∀C:Circuit (Fin (Fiber.Width m Q)),∀f:Table m,
    (∀u,(NW.allowed C u).card≤D)→N*(N*D+1)^2*m<Q→f∈Global.candidates (NW.allowed C) N→
    ∃T:Circuit (Fin m),T.gates≤K*(m+Q+N+(N*D+1)+C.gates+1)^d ∧ T.eval=f:=by
  obtain ⟨K,d,build⟩:=uniform collapse;refine ⟨K,d,?_⟩
  intro m Q N D pos prime;letI:Fact Q.Prime:=⟨prime⟩;intro C f cap gap fit
  let group:=Global.candidates (NW.allowed C) N
  have few:group.card<N*D+1:=Global.list_size (NW.allowed C) N D (N*D+1) cap
    (by simpa only [ZMod.card] using Global.parameters N D m Q gap)
  obtain ⟨S,short,unique⟩:=Global.anchors group f
  let order:=Fintype.equivFin S
  let a:=fun j=>((order.symm j):S).val
  let h:Header:=⟨m,pos,Q,prime,N,C,Fintype.card S,a,fun j=>f (a j)⟩
  have count:Fintype.card S≤N*D+1:=by simpa only [Fintype.card_coe] using short.trans few.le
  have small:scale h≤m+Q+N+(N*D+1)+C.gates:=by
    change m+Q+N+Fintype.card S+C.gates≤_;omega
  obtain ⟨T,fee,right⟩:=build h
  refine ⟨T,fee.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) d)),?_⟩
  funext u;apply Bool.eq_iff_iff.mpr;rw [right];constructor
  · rintro ⟨g,⟨dense,same⟩,at_⟩
    have only:g=f:=unique g dense (by
      intro v hv;let ix:=order (⟨v,hv⟩:S)
      have r:=same ix;change g (a ix)=f (a ix) at r;simpa only [a,ix,Equiv.symm_apply_apply] using r)
    exact only ▸ at_
  · intro at_;exact ⟨f,⟨fit,fun _=>rfl⟩,at_⟩
end Paper7.WilliamsIKW.Reconstruction
#print axioms Paper7.WilliamsIKW.Reconstruction.recovered
