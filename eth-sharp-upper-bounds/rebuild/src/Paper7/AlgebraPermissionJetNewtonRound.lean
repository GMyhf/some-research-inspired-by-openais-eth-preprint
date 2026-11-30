import Paper7.AlgebraPermissionJetSeedRound
import Paper7.AlgebraPermissionJetLinearPrint

/-! One actual Newton round uses retained register arrays for x*b,
b*(x*b), b+b and their difference. This equals b*(2-x*b) in the
original iterated quotient. All four intermediates have real banks. -/
namespace Paper7.PermissionJetNewtonRound
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell PermissionJetSeedRound Polynomial
open scoped Polynomial
def stage (w ell e x t d:ℕ):List Row:=
  let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q;let s:=next w ell e r
  PermissionJetProductFile.full w ell e x d t p++(PermissionJetProductFile.full w ell e d p t q++
    (PermissionJetLinearCells.full true w (ell*e) d d r++PermissionJetLinearCells.full false w (ell*e) r q s))
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
theorem executed {w ell:ℕ} (m:ℤ→Bool) (a t d:ℕ) (x b:AlgebraWord f w ell)
    (orig:a+size w ell (n+1)≤d) (tEnd:t+w*((n+1)*(n+1)*(n+1))≤d)
    (ax:rep f hm degree m a x) (cur:rep f hm degree m d b) (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let p:=next w ell (n+1) d;let q:=next w ell (n+1) p;let r:=next w ell (n+1) q;let s:=next w ell (n+1) r
    let out:=rows 0 m (stage w ell (n+1) a t d)
    (∀j:ℕ,j<p → out j=m j) ∧ rep f hm degree out s (b*(2-x*b)):=by
  let e:=n+1;let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q;let s:=next w ell e r
  have dp:d≤p:=Nat.le_add_right _ _;have pq:p≤q:=Nat.le_add_right _ _
  have qr:q≤r:=Nat.le_add_right _ _;have rs:r≤s:=Nat.le_add_right _ _
  let m1:=rows 0 m (PermissionJetProductFile.full w ell e a d t p)
  let m2:=rows 0 m1 (PermissionJetProductFile.full w ell e d p t q)
  let m3:=rows 0 m2 (PermissionJetLinearCells.full true w (ell*e) d d r)
  have first:=multiply f hm degree m a d t p x b ⟨orig.trans dp,le_rfl,tEnd.trans dp⟩ ax cur tc
  have table':=table_keep _ m m1 first.1 (tEnd.trans dp) tc
  have v1:rep f hm degree m1 d b:=unchanged f hm degree b first.1 le_rfl cur
  have second:=multiply f hm degree m1 d p t q b (x*b) ⟨pq,le_rfl,(tEnd.trans dp).trans pq⟩ v1 first.2 table'
  have v2:rep f hm degree m2 d b:=unchanged f hm degree b second.1 pq v1
  have third:=linear f hm degree true m2 d d r b b (pq.trans qr) (pq.trans qr) v2 v2
  have keepProd:rep f hm degree m3 q (b*(x*b)):=unchanged f hm degree _ third.1 le_rfl second.2
  have fourth:=linear f hm degree false m3 r q s (b+b) (b*(x*b)) le_rfl rs third.2 keepProd
  have result:act false (b+b) (b*(x*b))=b*(2-x*b):=by simp only [act,Bool.false_eq_true,if_false];ring
  dsimp only;simp only [stage,rows_append]
  exact ⟨fun j hj=>(fourth.1 j (hj.trans_le ((pq.trans qr).trans rs))).trans
    ((third.1 j (hj.trans_le (pq.trans qr))).trans ((second.1 j (hj.trans_le pq)).trans (first.1 j hj))),result ▸ fourth.2⟩
#print axioms executed
end Paper7.PermissionJetNewtonRound
