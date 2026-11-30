import Paper7.AlgebraPermissionExposedEndpointTable
import Paper7.WordMultiTapeFamilyWindow

/-! The first-fit program runs on the very same RAM where the
original signed file was decoded. Its per-edge endpoint arrays
are the computed initial window, with no copied incidence oracle. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionExposedRawPacking
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedVariableTest PermissionExposedFirstFit
  PermissionExposedBucketEndpoint PermissionExposedPackingBits PermissionExposedPackingReads PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical Matrix

def params (H Q R:Term d):Fin 3→Term d:=![H,Q,R]
def packed (H Q R N:Term d):Family d:=Family.Window.place PermissionExposedPackingRun.family (params H Q R) N
def family (B M L N X H Q R:Term d):Family d:=
  .seq (PermissionExposedEndpointTable.family B M L N X H Q N) (packed H Q R N)
def virtual (a:ℕ) (m:ℤ→Bool) (z:ℤ):Bool:=m ((a:ℤ)+z)
theorem virtual_(a:ℕ) (m:ℤ→Bool):Corresponds (a+·) m (virtual a m):=by
  intro i;change m ((a+i:ℕ):ℤ)=m ((a:ℤ)+(i:ℤ));rw [Nat.cast_add]

theorem computed {n q:ℕ} [NeZero q] (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (B M L N X H Q R:Term d) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(write F).length) (nn:X.eval v=n)
    (hh:H.eval v=total F) (qq:Q.eval v=q) (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v)
    (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v) (small:n≤N.eval v) (reserve:2≤R.eval v)
    (space:∀i<total F,∃u,fits (R.eval v) (state (R.eval v) (endpoint (q:=q) F) i) (endpoint (q:=q) F i) u):
    let K:=total F;let base:=N.eval v;let r:=R.eval v;let es:=endpoint (q:=q) F
    let out:=rows 0 raw ((family B M L N X H Q R).rows v)
    (∀i<K,∀s<q+2,∀c:Fin q,∀t<r,out (base+place (2*K*q) q r i s c.val t:ℕ)=values r es i s c.val t) ∧
    (∀i<K,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)) ∧
    agree base out raw:=by
  let k:=total F;let r:=R.eval v;let a:=N.eval v;let es:=endpoint (q:=q) F
  let A:=PermissionExposedEndpointTable.family B M L N X H Q N
  let first_:=rows 0 raw (A.rows v);let m:=virtual a first_
  obtain ⟨got,prior⟩:=PermissionExposedEndpointTable.computed F three raw known B M L N X H Q N v bb mm ll nn hh qq cap room small le_rfl raw (fun _ _=>rfl)
  have bounded (i:ℕ) (hi:i<k) (j:Fin q) (b:Bool):data 0 q i b.toNat j.val<2*k*q:=by
    have bz:b.toNat<2:=by cases b <;> decide
    change 0+(2*i+b.toNat)*q+j.val<_
    simpa only [Nat.zero_add] using PermissionExposedPackingBits.offset_lt (2*k) q (2*i+b.toNat) j.val (by omega) j.isLt
  have ports (i:ℕ) (hi:i<k):Source 0 i es m:=by
    intro j b
    have room_:=bounded i hi j b
    have width_:H.eval v*(2*q)=2*k*q:=by rw [hh];dsimp [k];ring
    have read_:=got (data 0 q i b.toNat j.val) (by rwa [width_])
    exact ((virtual_ a first_ _).symm.trans read_).trans (PermissionExposedPackingFile.data_bit es i b j)
  let p:=params H Q R
  have correct:=PermissionExposedPackingRun.computed (Family.Window.args p v) (q:=q) k r ⟨hh,qq,rfl⟩ es m reserve ports space
  have trans_:=Family.Window.run_exact PermissionExposedPackingRun.family p N v first_ m (virtual_ a first_)
  simp only [family,Family.rows,rows_append]
  refine ⟨?_,?_,?_⟩
  · intro i hi s hs c t ht;exact (trans_.1 _).trans (correct.1 i hi s hs c t ht)
  · intro i hi c b;exact (trans_.1 _).trans ((correct.2 _ (bounded i hi c b)).trans (ports i hi c b))
  · intro i hi;exact (trans_.2 i hi).trans (prior i hi)

#print axioms computed
end Paper7.PermissionExposedRawPacking
