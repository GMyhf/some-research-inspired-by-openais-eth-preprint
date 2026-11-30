import Paper7.CircuitBlocksBoundaryPrintedPair

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF NativeBinary
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def flags (kind:Bool) (c:Bank (Term k)):=if kind then c.links else c.pins
def accepted (kind:Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g):=if kind then linkFlag O p else flag O p
def sweep (kind:Bool) (c:Bank (Term k)) (d:Fmt (Term k)):Plan k:=
  times c.n (.guard_ (.read ((flags kind c).up.plus index)) (point kind c.up d.up index))
def render (c:Bank (Term k)) (d:Fmt (Term k)):Plan k:=.seq (sweep false c d) (sweep true c d)

theorem swept (kind:Bool) (c:Bank (Term k)) (d:Fmt (Term k)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)):
    text_ u m cap (sweep kind c d) v=batchRows ((w+g)*b) (accepted kind O p)
      (fun i=>text_ u m cap (point kind c.up d.up index) (extend v i)):=by
  classical
  have n:c.n.eval v=(w+g)*b:=ready.n
  have bounded:b+2*c.n.eval v+1≤c.limit.eval v:=ready.small
  have room:c.limit.eval v+1≤u:=ready.room
  have src:∀i<c.n.eval v,m ((flags kind c).eval v+i:ℕ)=accepted kind O p i:=by
    cases kind with
    | false=>rw [n];exact ready.ranks.pins.flat_read
    | true=>rw [n];exact ready.ranks.links.flat_read
  have fit:(flags kind c).eval v+c.n.eval v≤cap:=by
    cases kind with
    | false=>exact ready.frame _ (by simp [Bank.vals,Bank.map,flags])
    | true=>exact ready.frame _ (by simp [Bank.vals,Bank.map,flags])
  rw [sweep,repeat_ _ _ _ _ _ _ (by omega),←n,batchRows]
  apply List.flatMap_congr;intro i hi
  have h:=List.mem_range.mp hi
  have key:((.read ((flags kind c).up.plus index)):Rel (k+1)).holds (extend v i) m cap↔accepted kind O p i=true:=by
    change ((flags kind c).up.eval (extend v i)+index.eval (extend v i)<cap ∧ m _=true)↔_
    simp only [Term.lifted,index_value,Term.plus,Term.eval,Bin.eval]
    exact (and_iff_right (by omega)).trans (congrArg (·=true) (src i h)).to_iff
  change (if _ then _ else [])=if _ then _ else []
  rw [key];by_cases yes:accepted kind O p i=true <;>simp [yes]

theorem rendered (c:Bank (Term k)) (d:Fmt (Term k)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (shape:d.vals v=dims O p):
    text_ u m cap (render c d) v=Source.file O p Y X:=by
  change text_ u m cap (sweep false c d) v++text_ u m cap (sweep true c d) v=_
  rw [swept false c d v m cap u O p Y X ready,swept true c d v m cap u O p Y X ready]
  apply series
  · intro i hi on_
    simpa only [index_value] using printed_spoke c.up d.up index (extend v i) m cap u O p Y X
      (by rwa [Bank.lift]) (by rwa [Fmt.lift]) (by rw [index_value];change i<c.n.up.eval (extend v i);rw [Term.lifted];exact hi.trans_eq ready.n.symm) (by rwa [index_value])
  · intro i hi on_
    simpa only [index_value] using printed_link c.up d.up index (extend v i) m cap u O p Y X
      (by rwa [Bank.lift]) (by rwa [Fmt.lift]) (by rw [index_value];change i<c.n.up.eval (extend v i);rw [Term.lifted];exact hi.trans_eq ready.n.symm) (by rwa [index_value])

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.rendered

