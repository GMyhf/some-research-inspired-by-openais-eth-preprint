import Paper7.CircuitBlocksBoundaryPhysicalRow

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF NativeBinary CircuitLanguages.Relativized
open NativePhysicalSlots.Stream NativePhysicalSlots.File
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def env3 (v:Fin k→ℕ) (p l j:ℕ):=extend (extend (extend v p) l) j
def point (kind:Bool) (c:Bank (Term k)) (d:Fmt (Term k)) (i:Term k):Plan k:=
  bindRank c.pRank c.n i (bindRank c.lRank.up c.n.up i.up
    (bindMod i.up.up c.b.up.up (pair kind c.up.up.up d.up.up.up index index.up.up index.up)))

theorem point_value (kind:Bool) (c:Bank (Term k)) (d:Fmt (Term k)) (i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (hi:i.eval v<c.n.eval v):
    let k1:=CompactRank.count (flag O p) (i.eval v);let k2:=CompactRank.count (linkFlag O p) (i.eval v)
    text_ u m cap (point kind c d i) v=
      text_ u m cap (pair kind c.up.up.up d.up.up.up index index.up.up index.up) (env3 v k1 k2 (i.eval v%b)):=by
  let k1:=CompactRank.count (flag O p) (i.eval v);let k2:=CompactRank.count (linkFlag O p) (i.eval v)
  let u1:=extend v k1;let u2:=extend u1 k2
  let mid:=bindMod i.up.up c.b.up.up (pair kind c.up.up.up d.up.up.up index index.up.up index.up)
  let after:=bindRank c.lRank.up c.n.up i.up mid
  have n:c.n.eval v=(w+g)*b:=ready.n
  have b_:c.b.eval v=b:=ready.blocks
  have p1:RankBoard m (c.pRank.eval v) (c.n.eval v) (flag O p):=by rw [n];exact ready.ranks.pinRank
  have p2:RankBoard m (c.lRank.eval v) (c.n.eval v) (linkFlag O p):=by rw [n];exact ready.ranks.linkRank
  have s1:c.pRank.eval v+(c.n.eval v+1)*(c.n.eval v+1)≤cap:=ready.rankSpace _ (by simp [Bank.vals,Bank.map])
  have s2:c.lRank.eval v+(c.n.eval v+1)*(c.n.eval v+1)≤cap:=ready.rankSpace _ (by simp [Bank.vals,Bank.map])
  have bound:b+2*c.n.eval v+1≤c.limit.eval v:=ready.small
  have lim:c.limit.eval v+1≤u:=ready.room
  have r1:=rank_bind c.pRank c.n i after v m cap u (flag O p) hi.le (by omega) s1 p1
  have r2:=rank_bind c.lRank.up c.n.up i.up mid u1 m cap u (linkFlag O p) (by simpa only [u1,Term.lifted] using hi.le)
    (by rw [Term.lifted];omega) (by simpa only [u1,Term.lifted] using s2) (by simpa only [u1,Term.lifted] using p2)
  have pos:0<b:=by
    by_contra! none
    have z:b=0:=by omega
    rw [n,z,Nat.mul_zero] at hi;omega
  have r3:=mod_bind i.up.up c.b.up.up (pair kind c.up.up.up d.up.up.up index index.up.up index.up) u2 m cap u
    (by simpa only [u2,u1,Term.lifted,b_] using pos) (by simp only [u2,u1,Term.lifted,b_];omega)
  dsimp only;change text_ u m cap (bindRank c.pRank c.n i after) v=_
  rw [r1];change text_ u m cap after u1=_
  rw [r2];simp only [u1,Term.lifted] 
  change text_ u m cap mid u2=_
  rw [r3];simp only [u2,u1,k1,k2,env3,Term.lifted,b_]

theorem param_run (c:Bank (Term k)) (d:Fmt (Term k)) (v:Fin k→ℕ) (p l j:ℕ):
    let e:=env3 v p l j
    c.up.up.up.vals e=c.vals v ∧ d.up.up.up.vals e=d.vals v ∧ (index:Term (k+3)).eval e=j ∧
      ((index:Term (k+2)).up).eval e=l ∧ ((index:Term (k+1)).up.up).eval e=p:=by
  simp only [env3,Bank.lift,Fmt.lift,index_value,Term.lifted,and_self]

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.point_value

