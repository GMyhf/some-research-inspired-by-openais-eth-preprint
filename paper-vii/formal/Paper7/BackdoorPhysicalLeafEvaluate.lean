import Paper7.BackdoorPhysicalLeafPins

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
open Explicit Explicit.Scan Explicit.Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def bad (l:Layout k) (u i a b:Term k):Formula k:=both (cell l.terms l.N u i) (negative (pointBit l i a b))
def product (l:Layout k) (u a b:Term k):Formula k:=negative (.any l.N (bad l.up u.up (last k) a.up b.up))
def eventRead (l:Layout k) (row u a b:Term k):Formula k:=both (cell l.owners l.R u row) (product l u a b)

theorem product_read {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (u a b:Term k)
    (uu:u.eval v<(occurrences L).length) (aa:a.eval v≤n) (bb:b.eval v≤n):
    (product l u a b).Yields v m cap (termBit L B z (a.eval v) (b.eval v) (u.eval v)):=by
  let P:=fun i:Fin n=>Data.incidence L (u.eval v) i.val=true ∧ ¬valueAt B z (a.eval v) (b.eval v) i.val=true
  have child (i:Fin n):Test (bad l.up u.up (last k) a.up b.up) (extend v i.val) m cap (P i):=by
    let y:=extend v i.val;have raw:=s.up i.val
    have site_:=(at_cell l.terms.up l.N.up u.up (last k) y m cap _ (occurrences L).length n _ i.val (Data.incidence L)
      (Term.lifted ..) ((Term.lifted ..).trans s.N) (Term.lifted ..) (last_value ..) uu i.isLt s.termRoom s.terms)
    have point:=point_read raw (last k) a.up b.up (by rw [last_value];exact i.isLt) (by rwa [Term.lifted]) (by rwa [Term.lifted])
    have pos:Test (pointBit l.up (last k) a.up b.up) y m cap (valueAt B z (a.eval v) (b.eval v) i.val=true):=by
      simpa only [y,last_value,Term.lifted] using Test.of_bit point
    exact (Test.of_bit site_).both pos.negative
  have all_:=(Test.anyFin l.N (bad l.up u.up (last k) a.up b.up) v m cap s.N child).negative
  apply all_.bit;rw [term_iff];unfold P
  constructor
  · rintro h ⟨i,on_,off⟩;exact off (h i on_)
  · intro h i on_;by_contra off;exact h ⟨i,on_,off⟩

theorem event_read {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (rr u a b:Term k) (row:Fin r)
    (ix:rr.eval v=row.val) (uu:u.eval v<(occurrences L).length) (aa:a.eval v≤n) (bb:b.eval v≤n):
    (eventRead l rr u a b).Yields v m cap (eventBit L B z row (a.eval v) (b.eval v) (u.eval v)):=by
  exact binary_results _ _ _ (at_cell l.owners l.R u rr v m cap _ _ r _ row.val (Original.owner L) rfl s.R rfl ix uu row.isLt s.ownRoom s.owners)
    (product_read s u a b uu aa bb)

def evaluate (l:Layout k) (rr a b dst:Term k):Family k:=
  PermissionModulusFold.loop l.S dst Bool.xor false
    ((eventRead l.up rr.up (last k) a.up b.up).source (ResidueVerdict.next dst.up))

theorem evaluated {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (rr a b dst:Term k) (row:Fin r)
    (ix:rr.eval v=row.val) (aa:a.eval v≤n) (bb:b.eval v≤n) (high:cap≤dst.eval v):
    ResidueVerdict.Works cap (evaluate l rr a b dst) dst v m (sampleBit L B z row (a.eval v) (b.eval v)):=by
  unfold sampleBit;rw [←s.S]
  apply PermissionModulusFold.loop_value cap l.S dst Bool.xor false _ v m high
  intro j hj;let y:=extend v j
  let f:=eventRead l.up rr.up (last k) a.up b.up
  have read_:=event_read (s.up j) rr.up (last k) a.up b.up row ((Term.lifted ..).trans ix)
    (by rw [last_value];exact hj.trans_eq s.S) (by rwa [Term.lifted]) (by rwa [Term.lifted])
  have bit:f.value y m=eventBit L B z row (a.eval v) (b.eval v) j:=by simpa only [Term.lifted,last_value] using read_.2
  have end_:(ResidueVerdict.next dst.up).eval y=dst.eval v+1:=by change dst.up.eval y+1=_;rw [Term.lifted]
  rw [←bit];exact ResidueVerdict.formula cap f (ResidueVerdict.next dst.up) y m read_.1 (by rw [end_];omega)

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins.evaluated
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins.product_read
