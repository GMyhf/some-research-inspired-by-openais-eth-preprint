import Paper7.CircuitBlocksBoundaryPrefix
import Paper7.CircuitBlocksBoundaryFormats

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Relativized
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.GateQueries

def arrangement (N W G K B : Term k):Bank (Term k):=
  let U:=unitCount W G;let n:=U.times K;let P:=resultsAt N W G K;let L:=afterGrid P U K
  let A:=afterGrid L U K;let back:=endRank A n;let pw:=endRank back n
  ⟨n,K,P,L,A,back,pw,(K.plus (n.times (.constant 2))).plus (.constant 1),afterGrid (ownersAt G B) U B⟩

def prepare (N W G K B : Term k):Family k:=
  let U:=unitCount W G;let c:=arrangement N W G K B
  .seq (stage N W G K B) (.seq (rankStage U K c.pins) (PermissionExposedPublicPowers.family c.powers c.limit))

theorem kept_ranks (O:Owners w g b) (p:Program (Gate (Fin w)) g) (raw m:ℤ→Bool) (p0 l a d cap:ℕ)
    (old:Ranks O p raw p0 l a d) (keep:agree cap m raw) (n:ℕ) (size:n=(w+g)*b)
    (pins:p0+n≤cap) (links:l+n≤cap) (pr:a+(n+1)*(n+1)≤cap) (lr:d+(n+1)*(n+1)≤cap):Ranks O p m p0 l a d:=by
  subst n
  exact ⟨old.pins.retain pins keep,old.links.retain links keep,Board.retain old.pinRank pr keep,Board.retain old.linkRank lr keep⟩

theorem prepared (N W G K B:Term k) (v:Fin k→ℕ) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g)
    (Y X:Fin (wires O p*2)→Bool) (wi:W.eval v=w) (gs:G.eval v=g) (blocks:K.eval v=b) (bits:B.eval v=Code.width w g)
    (bfit:b≤2^Code.width w g) (safe:(input O p o Y X).length≤N.eval v):
    let c:=arrangement N W G K B;let m:=rows 0 (memory (input O p o Y X)) ((prepare N W G K B).rows v)
    Loaded O p Y X m ((top c.powers c.limit).eval v) ((succT c.limit).eval v) (c.vals v):=by
  let c:=arrangement N W G K B;let raw:=memory (input O p o Y X);let U:=unitCount W G
  let n:=(w+g)*b;let cbit:=(sourceFile O p o).length
  have u:U.eval v=w+g:=by change W.eval v+G.eval v=_;rw [wi,gs]
  have nn:c.n.eval v=n:=by change (U.times K).eval v=n;rw [Term.times_value,u,blocks]
  have bk:c.b.eval v=b:=blocks
  have l:c.links.eval v=c.pins.eval v+n:=by change (afterGrid c.pins U K).eval v=_;rw [after_value,u,blocks]
  have a:c.pRank.eval v=c.links.eval v+n:=by change (afterGrid c.links U K).eval v=_;rw [after_value,u,blocks]
  have z:c.lRank.eval v=c.pRank.eval v+(n+1)*(n+1):=by change (endRank c.pRank c.n).eval v=_;rw [rank_end,nn]
  have pow_:c.powers.eval v=c.lRank.eval v+(n+1)*(n+1):=by change (endRank c.lRank c.n).eval v=_;rw [rank_end,nn]
  have lim:c.limit.eval v=b+2*n+1:=by change K.eval v+(c.n.times (.constant 2)).eval v+1=_;rw [Term.times_value,nn,blocks];change b+n*2+1=_;omega
  have inputEnd:c.bits.eval v=cbit:=by
    obtain ⟨_,pos⟩:=position_values G B v gs bits;have len:=(source_shape O p o bfit).2.2.2
    change (afterGrid (ownersAt G B) U B).eval v=_;rw [after_value,pos,u,bits];exact len.symm
  have all_:cbit+(wires O p*2)*2≤N.eval v:=by simpa only [input,List.length_append,choice_size,cbit] using safe
  have first:(sourceFile O p o).length≤N.eval v:=by change cbit≤N.eval v;omega
  have low:N.eval v≤c.pins.eval v:=by
    change _≤(afterGrid (afterGrid (afterGrid N U K) G U) U K).eval v
    rw [after_value,after_value,after_value];omega
  let m1:=rows 0 raw ((stage N W G K B).rows v);let m2:=rows 0 m1 ((rankStage U K c.pins).rows v)
  let m3:=rows 0 m2 ((PermissionExposedPublicPowers.family c.powers c.limit).rows v)
  obtain ⟨prefix_,choices⟩:=given_bytes O p o Y X
  obtain ⟨ar,k1⟩:=original_bytes N W G K B v O p o raw wi gs blocks bits bfit first prefix_
  obtain ⟨rk,k2⟩:=ranked U K c.pins v m1 O p u blocks ar.pins
  obtain ⟨powers,k3⟩:=power_grid c.powers c.limit v m2
  have ranked_:Ranks O p m3 (c.pins.eval v) (c.links.eval v) (c.pRank.eval v) (c.lRank.eval v):=
    kept_ranks O p m2 m3 _ _ _ _ _ rk k3 n rfl (by rw [←l,pow_,z,a];omega) (by rw [←a,pow_,z];omega)
      (by rw [←z,pow_];omega) (by rw [pow_])
  let cap:=(top c.powers c.limit).eval v
  have cap_:c.powers.eval v≤cap:=by change c.powers.eval v≤c.powers.eval v+_;omega
  have k2':agree (c.links.eval v) m2 m1:=k2
  have keep:agree (N.eval v) m3 raw:=fun i h=>(k3 i (by rw [pow_,z,a,l];omega)).trans ((k2' i (by rw [l];omega)).trans (k1 i h))
  simp only [prepare,Family.rows,rows_append]
  change Loaded O p Y X m3 cap ((succT c.limit).eval v) (c.vals v)
  refine ⟨nn,bk,ranked_,?_,?_,powers,?_,le_rfl,?_,?_⟩
  · intro v' hv;change v'∈[c.pins.eval v,c.links.eval v] at hv;change v'+c.n.eval v≤cap
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rw [nn];rcases hv with rfl|rfl <;>omega
  · intro v' hv;change v'∈[c.pRank.eval v,c.lRank.eval v] at hv;change v'+(c.n.eval v+1)*(c.n.eval v+1)≤cap
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rw [nn];rcases hv with rfl|rfl <;>omega
  · change b+2*c.n.eval v+1≤c.limit.eval v;rw [nn,lim]
  · change c.bits.eval v+(wires O p*2)*2≤cap;rw [inputEnd];omega
  · intro i;change view m3 (c.bits.eval v+i.val*2) 2=_
    rw [inputEnd];apply (view_stable _ _ _ _ _ keep ?_).trans (choices i)
    have h:=Nat.mul_le_mul_right 2 i.isLt;rw [Nat.succ_mul] at h;omega

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.prepared

