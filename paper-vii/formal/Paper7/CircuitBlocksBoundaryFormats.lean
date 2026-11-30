import Paper7.CircuitBlocksBoundaryRender

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF NativeBinary CircuitLanguages.Relativized
open NativePhysicalSlots.Stream NativePhysicalSlots.File
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def format (c:Bank (Term k)) (i l:Term k):Plan k:=
  bindWidth c.powers c.limit (c.b.plus i)
    (bindWidth c.powers.up c.limit.up (i.plus l).up (render c.up.up ⟨i.up.up,index.up,index⟩))

theorem formatted (c:Bank (Term k)) (i l:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (ci:i.eval v=total O p) (cl:l.eval v=linkCount O p):
    text_ u m cap (format c i l) v=Source.file O p Y X:=by
  let a:=c.b.plus i;let b':=i.plus l
  let ds:Fmt (Term (k+2)):=⟨i.up.up,index.up,index⟩
  let inner:=render c.up.up ds;let next:=bindWidth c.powers.up c.limit.up b'.up inner
  have outer:a.eval v=vertices O p:=congrArg₂ Nat.add ready.blocks ci
  have wire:b'.eval v=wires O p:=congrArg₂ Nat.add ci cl
  obtain ⟨ip,lp⟩:=sizes O p
  have lim:b+2*((w+g)*b)+1≤c.limit.eval v:=by simpa only [←ready.n] using ready.small
  have av:a.eval v≤c.limit.eval v:=by rw [outer];unfold vertices;omega
  have bv:b'.eval v≤c.limit.eval v:=by rw [wire];unfold wires;omega
  have p1:=width_bind c.powers c.limit a next v m cap u ready.power av ready.room
  let v':=extend v (vertices O p).size
  have p2:=width_bind c.powers.up c.limit.up b'.up inner v' m cap u
    (by simpa only [v',Term.lifted] using ready.power) (by simpa only [v',Term.lifted] using bv)
    (by simpa only [v',Term.lifted] using ready.room)
  have evaluate:=rendered c.up.up ds (extend v' (wires O p).size) m cap u O p Y X (by rwa [Bank.lift,Bank.lift]) (by
    change Fmt.mk (i.up.up.eval _) (index.up.eval _) (index.eval _) = _
    simp only [v',Term.lifted,index_value,ci,dims])
  change text_ u m cap (bindWidth c.powers c.limit a next) v=_
  rw [p1,outer];change text_ u m cap next v'=_
  rw [p2];rw [show b'.up.eval v'=wires O p from (Term.lifted ..).trans wire];exact evaluate

def display (c:Bank (Term k)):Plan k:=
  bindRank c.pRank c.n c.n (bindRank c.lRank.up c.n.up c.n.up (format c.up.up index.up index))
theorem displayed (c:Bank (Term k)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)):
    text_ u m cap (display c) v=Source.file O p Y X:=by
  let n:=c.n.eval v;let v':=extend v (total O p);let inner:=format c.up.up index.up index
  let next:=bindRank c.lRank.up c.n.up c.n.up inner
  have cn:n=(w+g)*b:=ready.n
  have cap1:c.pRank.eval v+(n+1)*(n+1)≤cap:=ready.rankSpace _ (by simp [Bank.vals,Bank.map])
  have cap2:c.lRank.eval v+(n+1)*(n+1)≤cap:=ready.rankSpace _ (by simp [Bank.vals,Bank.map])
  have room:n+1≤u:=by have h:b+2*n+1≤c.limit.eval v:=ready.small;have l:c.limit.eval v+1≤u:=ready.room;omega
  have p1:=rank_bind c.pRank c.n c.n next v m cap u (flag O p) le_rfl room cap1 (by change RankBoard m _ n _;rw [cn];exact ready.ranks.pinRank)
  have p2:=rank_bind c.lRank.up c.n.up c.n.up inner v' m cap u (linkFlag O p) le_rfl (by rwa [Term.lifted])
    (by simpa only [v',Term.lifted] using cap2) (by rw [Term.lifted,Term.lifted];change RankBoard m _ n _;rw [cn];exact ready.ranks.linkRank)
  have pTotal:CompactRank.count (flag O p) (c.n.eval v)=total O p:=by change CompactRank.count _ n=_;rw [cn];rfl
  have lTotal:CompactRank.count (linkFlag O p) (c.n.up.eval v')=linkCount O p:=by rw [Term.lifted];change CompactRank.count _ n=_;rw [cn];rfl
  change text_ u m cap (bindRank c.pRank c.n c.n next) v=_;rw [p1,pTotal]
  change text_ u m cap next v'=_;rw [p2,lTotal]
  exact formatted c.up.up index.up index (extend v' (linkCount O p)) m cap u O p Y X
    (by rw [Bank.lift,Bank.lift];exact ready) (by rw [Term.lifted,index_value]) (index_value ..)

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.displayed

