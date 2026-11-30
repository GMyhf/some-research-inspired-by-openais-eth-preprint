import Paper7.AlgebraPermissionExposedMeasuredLayout

/-! The counter program derives its two actual allocator parameters
from its measured sizes and then runs the signed CNF first-fit table
on its own initial cursor bank. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionExposedAllocatedCore
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree CircuitLanguages.Preparation
  PermissionExposedScheduleRun PermissionExposedMeasuredLayout PermissionExposedRawLayoutFile
  PermissionExposedPackingBits PermissionExposedVariableTest PermissionExposedFirstFit PermissionExposedBucketEndpoint
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionIndexedFile
open scoped Classical

def target (B M L N X H:Term d):Family (d+2):=
  PermissionExposedRawPacking.family B.up.up M.up.up L.up.up N.up.up X.up.up H.up.up
    (ResidueSlices.index d).up (ResidueSlices.index (d+1))
def family (B M L N X H:Term d):Family d:=
  let U:=highT X M H;let a:=baseT N U;let max_:=boundT U
  PermissionExposedScheduleRun.family (target B M L a X H) N U (lowT X M H) (liveT a H max_)

theorem computed {n:ℕ} (F:CNF (Fin n)) (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3)
    (raw:ℤ→Bool) (known:Known F raw) (B M L N X H:Term d) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(PermissionIndexedFile.write F).length)
    (nn:X.eval v=n) (hh:H.eval v=total F)
    (fence:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v) (nle:n≤N.eval v):
    let q:=bins_ F;let r:=slots_ F;let K:=total F;let es:=endpoint (q:=bins_ F) F
    let base:=(baseT N (highT X M H)).eval v;let out:=rows 0 raw ((family B M L N X H).rows v)
    (∀i<K,∀h<q+2,∀c:Fin q,∀t<r,out (base+place (2*K*q) q r i h c.val t:ℕ)=values r es i h c.val t) ∧
      (∀i<K,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)):=by
  let U:=highT X M H;let Z:=lowT X M H;let A:=baseT N U;let S:=boundT U;let J:=liveT A H S
  let q:=bins_ F;let r:=slots_ F;let K:=total F;let s:=PermissionExposedGeometry.s F;let ports:=PermissionExposedGeometry.m F
  let g:=target B M L A X H;let mem:=rows 0 raw ((PermissionExposedScheduleFields.both N U Z S).rows v)
  have spec:=source_sizes F X M H v nn mm hh
  obtain ⟨prev,next_⟩:=run g s ports N U Z J v raw spec.1 spec.2
  have old:Known F mem:=known_below F raw mem known (N.eval v) (ll ▸ fence) prev
  let z:=extend (extend v q) r
  have lifted (T:Term d):T.up.up.eval z=T.eval v:=by simp only [z,Term.lifted]
  have qv:(ResidueSlices.index d).up.eval z=q:=by simp only [z,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have rv:(ResidueSlices.index (d+1)).eval z=r:=by simp only [z,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have late:N.eval v≤A.eval v:=enough N U v
  have correct:=PermissionExposedRawPacking.computed (q:=q) F three mem old B.up.up M.up.up L.up.up A.up.up X.up.up H.up.up
    (ResidueSlices.index d).up (ResidueSlices.index (d+1)) z ((lifted B).trans bb) ((lifted M).trans mm) ((lifted L).trans ll) ((lifted X).trans nn)
    ((lifted H).trans hh) qv (by rw [lifted,lifted];exact fence.trans late) (by rw [lifted,lifted,lifted];exact room.trans late)
    (by rw [lifted];exact nle.trans late) (rv.symm ▸ room_ F) (rv.symm ▸ fits_ F small three)
  have sv:S.eval v=6*PermissionExposedScheduleNumbers.limit s ports:=by
    rw [show S=(Term.constant 6).times U from rfl,Term.times_value,spec.2];rfl
  have qr:=both_fit s ports
  have cap_:A.eval v+cells K q r≤J.eval v:=by
    rw [show J=liveT A H S from rfl,range_,hh]
    exact Nat.add_le_add_left (increasing K q r _ (sv ▸ qr.1) (sv ▸ qr.2)) _
  have state_:agree (J.eval v) (rows 0 raw ((family B M L N X H).rows v)) (rows 0 mem (g.rows z)):=next_
  dsimp only
  constructor
  · intro i hi h hl c t ht
    apply (state_ _ ((Nat.add_lt_add_left (slot_inside K q r i h c.val t hi hl c.isLt ht) _).trans_le cap_)).trans
    simpa only [lifted,rv] using correct.1 i hi h hl c t (rv.symm ▸ ht)
  · intro i hi c a
    apply (state_ _ ((Nat.add_lt_add_left (port_inside K q r i c a hi) _).trans_le cap_)).trans
    simpa only [lifted,rv] using correct.2.1 i hi c a

#print axioms computed
end Paper7.PermissionExposedAllocatedCore
