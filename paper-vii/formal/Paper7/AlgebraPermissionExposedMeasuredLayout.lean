import Paper7.AlgebraPermissionExposedScheduleRun
import Paper7.AlgebraPermissionExposedRawLayoutFile

/-! An explicit common interval contains every true endpoint, fit,
chosen-column and load cell of the original schedule. Computing and
selecting the allocation parameters preserves the original cursor bank. -/
namespace Paper7.PermissionExposedMeasuredLayout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation
  PermissionExposedScheduleRun PermissionExposedScheduleFields PermissionExposedPublicPowers
  PermissionExposedPackingBits PermissionExposedVariableTest
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionIndexedFile
open scoped Classical

def sizes (X M H:Term d):=(X.plus M).plus (((Term.constant 2).times H).plus (.constant 2))
def lowT (X M H:Term d):=(Term.constant PermissionUniversalLinearSize.constant).times (sizes X M H)
def highT (X M H:Term d):=(Term.constant (2^131072+2*PermissionUniversalLinearSize.constant)).times (sizes X M H)
def baseT (N U:Term d):=stop_ N U (boundT U)
def cells (h q r:ℕ):=2*h*q+h*((q+2)*(q*r))
def liveT (N H S:Term d):=N.plus ((((Term.constant 2).times H).times S).plus (H.times ((S.plus (.constant 2)).times (S.times S))))
theorem range_ (N H S:Term d) (v:Fin d→ℕ):(liveT N H S).eval v=N.eval v+cells (H.eval v) (S.eval v) (S.eval v):=by
  simp only [liveT,cells,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem increasing (h q r S:ℕ) (qle:q≤S) (rle:r≤S):cells h q r≤cells h S S:=by
  apply Nat.add_le_add (Nat.mul_le_mul_left _ qle)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right qle _) (Nat.mul_le_mul qle rle))
theorem slot_inside (H q R i h c t:ℕ) (hi:i<H) (hh:h<q+2) (hc:c<q) (ht:t<R):
    place (2*H*q) q R i h c t<cells H q R:=by
  have lo:=Cuboid.inside (2*H*q) H (q+2) (q*R) i h (c*R+t) hi hh (offset_lt q R c t hc ht)
  simpa only [place,PermissionExposedGrid4.index,Cuboid.index,cells,Nat.add_assoc] using lo
theorem port_inside (H q R i:ℕ) (c:Fin q) (p:Bool) (hi:i<H):data 0 q i p.toNat c.val<cells H q R:=by
  have pp:p.toNat<2:=by cases p <;> decide
  have off:=offset_lt (2*H) q (2*i+p.toNat) c.val (by omega) c.isLt
  simp only [data,Nat.zero_add,cells];omega

theorem source_sizes {n:ℕ} (F:CNF (Fin n)) (X M H:Term d) (v:Fin d→ℕ)
    (xs:X.eval v=n) (ms:M.eval v=F.length) (hs:H.eval v=total F):
    (lowT X M H).eval v=PermissionExposedScheduleNumbers.lower (PermissionExposedGeometry.s F) (PermissionExposedGeometry.m F) ∧
      (highT X M H).eval v=PermissionExposedScheduleNumbers.limit (PermissionExposedGeometry.s F) (PermissionExposedGeometry.m F):=by
  simp only [lowT,highT,sizes,Term.times_value,Term.plus,Term.eval,Bin.eval,xs,ms,hs,PermissionExposedScheduleNumbers.lower,
    PermissionExposedScheduleNumbers.limit,PermissionExposedGeometry.s,PermissionExposedGeometry.m,Fintype.card_fin,
    PermissionUniversalLinearSize.base,measured,Nat.add_assoc,and_self]

theorem enough (N U:Term d) (v:Fin d→ℕ):N.eval v≤(baseT N U).eval v:=by
  change N.eval v≤(top N U).eval v+_+_;rw [boundary];omega

theorem known_below {n:ℕ} (F:CNF (Fin n)) (raw old:ℤ→Bool) (known:Known F raw) (N:ℕ)
    (cap:(write F).length+(F.length+1)*((write F).length+1)≤N) (save:agree N old raw):Known F old:=by
  constructor
  · intro j hj;exact (known.1 j hj).trans (save j (by omega)).symm
  · intro c hc t ht
    have inside:=Cuboid.inside (write F).length (F.length+1) 1 ((write F).length+1) c 0 t (by omega) (by decide) (by omega)
    rw [Nat.one_mul] at inside
    exact (save _ (inside.trans_le cap)).trans (known.2 c hc t ht)

#print axioms source_sizes
#print axioms known_below
end Paper7.PermissionExposedMeasuredLayout
