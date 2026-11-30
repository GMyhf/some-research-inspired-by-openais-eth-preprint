import Paper7.CircuitBlocksBoundaryRowPlan

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF NativeBinary CircuitLanguages.Relativized
open NativePhysicalSlots.Stream NativePhysicalSlots.File
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def wireT (link:Bool) (d:Fmt (Term k)) (pr lr:Term k):Term k:=if link then d.pins.plus lr else pr
def leftT (link side:Bool) (c:Bank (Term k)) (j pr:Term k):Term k:=
  if link then (c.b.plus pr).plus (.constant side.toNat) else if side then c.b.plus pr else j
def dated (q:Term k) (side:Bool):Term k:=(q.times (.constant 2)).plus (.constant side.toNat)
def event (link side:Bool) (c:Bank (Term k)) (d:Fmt (Term k)) (j pr lr:Term k):Plan k:=
  let r:=wireT link d pr lr
  row c d (leftT link side c j pr) r (dated r side)
def pair (link:Bool) (c:Bank (Term k)) (d:Fmt (Term k)) (j pr lr:Term k):Plan k:=
  .seq (event link false c d j pr lr) (event link true c d j pr lr)

theorem date_value (x:Term k) (side:Bool) (v:Fin k→ℕ):(dated x side).eval v=x.eval v*2+side.toNat:=by
  change (x.times (.constant 2)).eval v+side.toNat=_;rw [Term.times_value];rfl

def Cell (O:Owners w g b) (p:Program (Gate (Fin w)) g) (q:(chain O p).Pin):ℕ:=
  addr (signal O p q.1)*b+((chain O p).block q).val

theorem spoke (c:Bank (Term k)) (d:Fmt (Term k)) (j pr lr:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (shape:d.vals v=dims O p) (q:(chain O p).Pin) (side:Bool)
    (block:j.eval v=((chain O p).block q).val) (rank:pr.eval v=CompactRank.count (flag O p) (Cell O p q)):
    text_ u m cap (event false side c d j pr lr) v=
      edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X ((edgeId O p (.inl q,side)).val):=by
  have ends:=spoke_ends O p q side
  apply spelled_row c d _ _ _ v m cap u O p Y X ready shape
  · rw [date_value];exact congrArg (fun x:ℕ=>x*2+side.toNat) rank |>.trans ends.1.symm
  · change (if side then c.b.plus pr else j).eval v=_
    rw [ends.2.2];cases side with | false=>exact block | true=>exact congrArg₂ Nat.add ready.blocks rank
  · exact rank.trans ends.2.1.symm

theorem link (c:Bank (Term k)) (d:Fmt (Term k)) (j pr lr:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (shape:d.vals v=dims O p) (q:(chain O p).Link) (side:Bool)
    (pin:pr.eval v=CompactRank.count (flag O p) (Cell O p ((chain O p).older q)))
    (rank:lr.eval v=CompactRank.count (linkFlag O p) (Cell O p ((chain O p).older q))):
    text_ u m cap (event true side c d j pr lr) v=
      edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X ((edgeId O p (.inr q,side)).val):=by
  have ends:=link_ends O p q side
  have right:(wireT true d pr lr).eval v=total O p+CompactRank.count (linkFlag O p) (Cell O p ((chain O p).older q)):=
    congrArg₂ Nat.add (congrArg Fmt.pins shape) rank
  apply spelled_row c d _ _ _ v m cap u O p Y X ready shape
  · rw [date_value];exact (congrArg (fun x:ℕ=>x*2+side.toNat) right).trans ends.1.symm
  · apply Eq.trans _ ends.2.2.symm
    exact congrArg (fun x:ℕ=>x+side.toNat) (congrArg₂ Nat.add ready.blocks pin)
  · exact right.trans ends.2.1.symm

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.spoke
#print axioms Paper7.CircuitBlocks.Boundary.Emit.link

