import Paper7.BackdoorPhysicalLogic
import Paper7.BackdoorPhysicalOrder

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

structure File (k:ℕ) where
  N:Term k
  S:Term k
  table_:Term k
  mask:Term k

def File.up (F:File k):File (k+1):=⟨F.N.up,F.S.up,F.table_.up,F.mask.up⟩
def memAt (B:Support n) (i:ℕ):Bool:=if h:i<n then decide ((⟨i,h⟩:Fin n)∈B) else false
theorem mem_at (B:Support n) (i:Fin n):memAt B i.val=decide (i∈B):=by simp [memAt,i.isLt]

structure Read (F:File k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) (L:Input n r) (B:Support n):Prop where
  nval:F.N.eval v=n
  sval:F.S.eval v=(occurrences L).length
  tableRoom:F.table_.eval v+(occurrences L).length*n≤D
  maskRoom:F.mask.eval v+n≤D
  bits:Board m (F.table_.eval v) (occurrences L).length n (Data.incidence L)
  maskBits:Line m (F.mask.eval v) n (memAt B)

theorem Read.up {F:File k} {L:Input n r} {B:Support n} (R:Read F v m D L B) (i:ℕ):Read F.up (extend v i) m D L B:=by
  constructor <;>simp only [File.up,Term.lifted] <;>first |exact R.nval|exact R.sval|exact R.tableRoom|exact R.maskRoom|exact R.bits|exact R.maskBits

structure Coords (k:ℕ) where
  i:Term k
  j:Term k
  h:Term k
def Coords.up (c:Coords k):Coords (k+1):=⟨c.i.up,c.j.up,c.h.up⟩
def Names (c:Coords k) (v:Fin k→ℕ) (t:Triple n):Prop:=
  c.i.eval v=t.first_.val ∧ c.j.eval v=t.second.val ∧ c.h.eval v=t.third.val
theorem Names.up {c:Coords k} {t:Triple n} (h:Names c v t) (j:ℕ):Names c.up (extend v j) t:=by simpa only [Names,Coords.up,Term.lifted] using h

def separate (c:Coords k):Formula k:=
  both (negative (eqBit c.i c.j)) (both (negative (eqBit c.i c.h)) (negative (eqBit c.j c.h)))
def free (F:File k) (c:Coords k):Formula k:=
  both (negative (lineBit F.mask c.i)) (both (negative (lineBit F.mask c.j)) (negative (lineBit F.mask c.h)))
def candidate (F:File k) (c:Coords k):Formula k:=both (separate c) (both (free F c) (Data.joint F.N F.S F.table_ c.i c.j c.h))

theorem separated (c:Coords k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) (t:Triple n) (at_:Names c v t):
    Test (separate c) v m D t.distinct:=by
  let e:=((Test.eq c.i c.j v m D).negative.both (((Test.eq c.i c.h v m D).negative).both (Test.eq c.j c.h v m D).negative))
  apply e.congr;rw [at_.1,at_.2.1,at_.2.2];constructor
  · rintro ⟨x,y,z⟩;exact ⟨fun h=>x (congrArg Fin.val h),fun h=>y (congrArg Fin.val h),fun h=>z (congrArg Fin.val h)⟩
  · rintro ⟨x,y,z⟩;exact ⟨fun h=>x (Fin.ext h),fun h=>y (Fin.ext h),fun h=>z (Fin.ext h)⟩

theorem reading {F:File k} {L:Input n r} {B:Support n} (R:Read F v m D L B) (x:Term k) (i:Fin n) (ix:x.eval v=i.val):
    Test (lineBit F.mask x) v m D (i∈B):=by
  have z:=line_at F.mask x v m n D (memAt B) R.maskRoom (ix ▸ i.isLt) R.maskBits
  exact (Test.of_bit z).congr (by rw [ix,mem_at,decide_eq_true_eq])

theorem freed {F:File k} {L:Input n r} {B:Support n} (R:Read F v m D L B) (c:Coords k) (t:Triple n) (at_:Names c v t):
    Test (free F c) v m D (Disjoint t.parts B):=by
  let e:=((reading R c.i t.first_ at_.1).negative.both (((reading R c.j t.second at_.2.1).negative).both (reading R c.h t.third at_.2.2).negative))
  apply e.congr
  rw [Finset.disjoint_left];constructor
  · rintro ⟨a,b,c⟩ x hx
    rcases (show x=t.first_ ∨ x=t.second ∨ x=t.third by simpa [Triple.parts] using hx) with rfl|rfl|rfl <;>assumption
  · intro z;exact ⟨z ((t.points _).mpr ⟨0,rfl⟩),z ((t.points _).mpr ⟨1,rfl⟩),z ((t.points _).mpr ⟨2,rfl⟩)⟩

theorem candidate_test {F:File k} {L:Input n r} {B:Support n} (R:Read F v m D L B) (c:Coords k) (t:Triple n) (at_:Names c v t):
    Test (candidate F c) v m D (active L B t=true):=by
  have cell:=Data.joint_value F.N F.S F.table_ c.i c.j c.h v m D n (occurrences L).length (Data.incidence L)
    R.nval R.sval (at_.1 ▸ t.first_.isLt) (at_.2.1 ▸ t.second.isLt) (at_.2.2 ▸ t.third.isLt) R.tableRoom R.bits
  have contains:Test (Data.joint F.N F.S F.table_ c.i c.j c.h) v m D (∃j U,U∈L j ∧ t.parts⊆U):=by
    apply (Test.of_bit cell).congr
    rw [at_.1,at_.2.1,at_.2.2];exact Data.used_iff L t
  exact ((separated c v m D t at_).both ((freed R c t at_).both contains)).congr (on_ L B t).symm

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.candidate_test
