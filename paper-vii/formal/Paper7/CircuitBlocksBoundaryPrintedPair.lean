import Paper7.CircuitBlocksBoundaryRowBinds
import Paper7.CircuitBlocksBoundarySeries

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF NativeBinary CircuitLanguages.Relativized
open NativePhysicalSlots.Stream NativePhysicalSlots.File
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

theorem block_mod (O:Owners w g b) (p:Program (Gate (Fin w)) g) (q:(chain O p).Pin):
    Cell O p q%b=((chain O p).block q).val:=by
  rw [Cell,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt ((chain O p).block q).isLt]

theorem printed_spoke (c:Bank (Term k)) (d:Fmt (Term k)) (i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (shape:d.vals v=dims O p) (hi:i.eval v<c.n.eval v) (on_:flag O p (i.eval v)=true):
    let r:=CompactRank.count (flag O p) (i.eval v)
    let emit:=edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X
    text_ u m cap (point false c d i) v=emit (r*2)++emit (r*2+1):=by
  let n:=i.eval v;let a:=CompactRank.count (flag O p) n;let z:=CompactRank.count (linkFlag O p) n
  let v':=env3 v a z (n%b);let emit:=edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X
  let idx:Fin ((w+g)*b):=⟨n,hi.trans_eq ready.n⟩
  let q:=(pinSpot O p).symm ⟨idx,on_⟩
  have known:Cell O p q=n:=(spot_value O p q).symm.trans (congrArg (fun a:{j:Fin ((w+g)*b) // flag O p j.val=true}=>a.val.val) ((pinSpot O p).apply_symm_apply ⟨idx,on_⟩))
  obtain ⟨bank,format,j,lr,pr⟩:=param_run c d v a z (n%b)
  have value (t:Bool):text_ u m cap (event false t c.up.up.up d.up.up.up index index.up.up index.up) v'=emit (a*2+t.toNat):=by
    have raw:=spoke c.up.up.up d.up.up.up index index.up.up index.up v' m cap u O p Y X (bank ▸ ready) (format.trans shape) q t
      (j.trans ((congrArg (·%b) known.symm).trans (block_mod O p q))) (by rw [known];exact pr)
    apply raw.trans;apply congrArg emit
    have at_:=(spoke_ends O p q t).1
    change _=CompactRank.count (flag O p) (Cell O p q)*2+t.toNat at at_;rwa [known] at at_
  rw [point_value false c d i v m cap u O p Y X ready hi]
  exact congrArg₂ List.append (value false) (value true)

theorem printed_link (c:Bank (Term k)) (d:Fmt (Term k)) (i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (shape:d.vals v=dims O p) (hi:i.eval v<c.n.eval v) (on_:linkFlag O p (i.eval v)=true):
    let r:=total O p+CompactRank.count (linkFlag O p) (i.eval v)
    let emit:=edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X
    text_ u m cap (point true c d i) v=emit (r*2)++emit (r*2+1):=by
  let n:=i.eval v;let a:=CompactRank.count (flag O p) n;let z:=CompactRank.count (linkFlag O p) n
  let v':=env3 v a z (n%b);let emit:=edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X
  let idx:Fin ((w+g)*b):=⟨n,hi.trans_eq ready.n⟩
  obtain ⟨q,yes⟩:=(link_bijective O p).2 (⟨idx,on_⟩:_)
  have known:Cell O p ((chain O p).older q)=n:=(spot_value O p ((chain O p).older q)).symm.trans
    (congrArg (fun a:{j:Fin ((w+g)*b) // linkFlag O p j.val=true}=>a.val.val) yes)
  obtain ⟨bank,format,j,lr,pr⟩:=param_run c d v a z (n%b)
  have value (t:Bool):text_ u m cap (event true t c.up.up.up d.up.up.up index index.up.up index.up) v'=emit ((total O p+z)*2+t.toNat):=by
    have raw:=link c.up.up.up d.up.up.up index index.up.up index.up v' m cap u O p Y X (bank ▸ ready) (format.trans shape) q t
      (by rw [known];exact pr) (by rw [known];exact lr)
    apply raw.trans;apply congrArg emit
    have at_:=(link_ends O p q t).1
    change _=(total O p+CompactRank.count (linkFlag O p) (Cell O p ((chain O p).older q)))*2+t.toNat at at_
    rwa [known] at at_
  rw [point_value true c d i v m cap u O p Y X ready hi]
  exact congrArg₂ List.append (value false) (value true)

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.printed_spoke
#print axioms Paper7.CircuitBlocks.Boundary.Emit.printed_link

