import Paper7.BackdoorPhysicalLeafSourceLayout

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def prepare (N R S:Term k):Family k:=
  let size:=rawSize N R S
  .seq (flip N size) (rankBook size (loc N R S).book N)

theorem ready (L:BackdoorCount.Input n r) (B z:Support n) (N R S:Term k) (v:Fin k→ℕ)
    (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length):
    Pins.Seen (loc N R S) v (rows 0 (memory (contents L B z)) ((prepare N R S).rows v)) ((dest N R S).eval v) L B z:=by
  let s:=(occurrences L).length;let xs:=contents L B z;let m:=memory xs
  let w:=n+n+s*r+s*n;let bk:=w+n;let g:=(n+1)*(n+1)
  let lay:=loc N R S;let p:=rawSize N R S;let C:=dest N R S
  have p_:p.eval v=w:=by simp only [p,rawSize,Term.plus,Term.eval,Bin.eval,Term.times_value,nv,rv,sv];rfl
  have bk_:lay.book.eval v=bk:=by change p.eval v+N.eval v=_;rw [p_,nv]
  have cap:C.eval v=bk+g:=by rw [show C=endRank lay.book N from rfl,rank_end,bk_,nv]
  obtain ⟨mask,fixed_,owners,terms⟩:=bits L B z
  have mx:Line m 0 (N.eval v) (memAt B):=by rw [nv];exact mask
  have cm:=flipped N p v m (memAt B) (by rw [nv,p_];dsimp [w];omega) mx
  let m1:=rows 0 m ((flip N p).rows v)
  have fresh:∀i<N.eval v,m1 (p.eval v+i:ℕ)=memAt Bᶜ i:=by
    intro i hi;have c:=cm.1 i hi;have below:=hi.trans_eq nv
    simpa only [memAt,dif_pos below,Finset.mem_compl,decide_not] using c
  have rr:=rank_written p lay.book N v m1 (memAt Bᶜ) fresh (by rw [p_,bk_,nv])
  let m2:=rows 0 m1 ((rankBook p lay.book N).rows v)
  have keep:agree w m2 m:=by
    intro j hj;exact (rr.2 j (by rw [bk_];dsimp [bk];omega)).trans (cm.2 j (by rw [p_];exact hj))
  have N_:lay.N.eval v=n:=nv
  have R_:lay.R.eval v=r:=rv
  have S_:lay.S.eval v=s:=sv
  have masks:lay.mask.eval v=0:=rfl
  have zs:lay.fixed_.eval v=n:=nv
  have os:lay.owners.eval v=n+n:=by change N.eval v+N.eval v=n+n;rw [nv]
  have ts:lay.terms.eval v=n+n+s*r:=by change lay.owners.eval v+(S.times R).eval v=_;rw [os,Term.times_value,sv,rv]
  have tb:lay.terms.eval v+s*n≤w:=by rw [ts]
  have ob:lay.owners.eval v+s*r≤w:=by rw [os];unfold w;omega
  have mb:lay.mask.eval v+n≤w:=by rw [masks];unfold w;omega
  have zb:lay.fixed_.eval v+n≤w:=by rw [zs];unfold w;omega
  have high:w≤C.eval v:=by rw [cap];unfold bk;omega
  change Pins.Seen lay v (rows 0 m ((Family.seq (flip N p) (rankBook p lay.book N)).rows v)) (C.eval v) L B z
  simp only [Family.rows,rows_append]
  change Pins.Seen lay v m2 (C.eval v) L B z
  refine ⟨N_,R_,S_,tb.trans high,ob.trans high,mb.trans high,zb.trans high,?_,?_,?_,?_,?_,?_⟩
  · rw [bk_,cap]
  · rw [ts];exact terms.retain (ts ▸ tb) keep
  · rw [os];exact owners.retain (os ▸ ob) keep
  · rw [masks];exact mask.keep (masks ▸ mb) keep
  · rw [zs];exact fixed_.keep (zs ▸ zb) keep
  · simpa only [nv] using rr.1

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original.ready

