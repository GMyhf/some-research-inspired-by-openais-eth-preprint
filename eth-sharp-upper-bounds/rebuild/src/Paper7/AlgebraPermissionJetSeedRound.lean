import Paper7.AlgebraPermissionJetRingRegisters
import Paper7.AlgebraPermissionJetProductPrint

/-! Two full products realize one residue-field powering step. All
source and structure words survive the actual intermediate product. -/
namespace Paper7.PermissionJetSeedRound
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell Polynomial
open scoped Polynomial
def size (w ell e:ℕ):=w*(ell*e)
def next (w ell e d:ℕ):=d+size w ell e
def stage (w ell e x t d:ℕ):List Row:=
  let p:=next w ell e d;let q:=next w ell e p
  PermissionJetProductFile.full w ell e d x t p++PermissionJetProductFile.full w ell e p p t q
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
theorem executed {w ell:ℕ} (m:ℤ→Bool) (a t d:ℕ) (x b:AlgebraWord f w ell)
    (orig:a+size w ell (n+1)≤d) (tEnd:t+w*((n+1)*(n+1)*(n+1))≤d)
    (ax:rep f hm degree m a x) (cur:rep f hm degree m d b) (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let p:=next w ell (n+1) d;let q:=next w ell (n+1) p
    let out:=rows 0 m (stage w ell (n+1) a t d)
    (∀j:ℕ,j<p → out j=m j) ∧ rep f hm degree out q ((b*x)*(b*x)):=by
  let e:=n+1;let p:=next w ell e d;let q:=next w ell e p
  have dp:d≤p:=Nat.le_add_right _ _;have pq:p≤q:=Nat.le_add_right _ _
  let after:=rows 0 m (PermissionJetProductFile.full w ell e d a t p)
  have first:=multiply f hm degree m d a t p b x ⟨le_rfl,orig.trans dp,tEnd.trans dp⟩ cur ax tc
  have table':=table_keep _ m after first.1 (tEnd.trans dp) tc
  have square:=multiply f hm degree after p p t q (b*x) (b*x)
    ⟨le_rfl,le_rfl,(tEnd.trans dp).trans pq⟩ first.2 first.2 table'
  dsimp only;simp only [stage,rows_append]
  exact ⟨fun j hj=>(square.1 j (hj.trans_le pq)).trans (first.1 j hj),square.2⟩
#print axioms executed
end Paper7.PermissionJetSeedRound
