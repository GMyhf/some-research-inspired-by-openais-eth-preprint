import Paper7.AlgebraPermissionJetNewtonRound
import Paper7.AlgebraPermissionCoordinateUnit

/-! Iterate the real powering or Newton block in successive fresh
banks. The original source and generated structure table are read
from the preserved prefix at every round. -/
namespace Paper7.PermissionJetInverseLoop
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell PermissionJetSeedRound Polynomial
open scoped Polynomial
def jump (newton:Bool):ℕ:=if newton then 4 else 2
def pos (newton:Bool) (w ell e d i:ℕ):=d+size w ell e*(jump newton*i)
def block (newton:Bool) (w ell e a t d:ℕ):List Row:=
  if newton then PermissionJetNewtonRound.stage w ell e a t d else PermissionJetSeedRound.stage w ell e a t d
def file (newton:Bool) (w ell e a t d count:ℕ):List Row:=
  (List.range count).flatMap (fun i=>block newton w ell e a t (pos newton w ell e d i))

def orbit {R:Type} [CommRing R] (newton:Bool) (x s:R):ℕ→R
  | 0=>s
  | r+1=>let b:=orbit newton x s r
          if newton then b*(2-x*b) else (b*x)*(b*x)
theorem seed {R:Type} [CommRing R] (x:R) (r:ℕ):orbit false x 1 r=PermissionCoordinateUnit.seed x r:=by
  induction r with
  | zero=>rfl
  | succ r ih=>simp only [orbit,Bool.false_eq_true,if_false,ih,PermissionCoordinateUnit.seed]
theorem lifted {R:Type} [CommRing R] (x s:R) (r:ℕ):orbit true x s r=PermissionCoordinateUnit.lift x r s:=by
  induction r with
  | zero=>rfl
  | succ r ih=>simp only [orbit,if_true,ih,PermissionCoordinateUnit.lift]

variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
theorem run_ {w ell:ℕ} (newton:Bool) (m:ℤ→Bool) (a t d count:ℕ) (x s:AlgebraWord f w ell)
    (aEnd:a+size w ell (n+1)≤d) (tEnd:t+w*((n+1)*(n+1)*(n+1))≤d)
    (ax:rep f hm degree m a x) (sx:rep f hm degree m d s) (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let out:=rows 0 m (file newton w ell (n+1) a t d count)
    (∀j:ℕ,j<d → out j=m j) ∧ rep f hm degree out (pos newton w ell (n+1) d count) (orbit newton x s count):=by
  let e:=n+1
  induction count with
  | zero=>simp only [file,List.range_zero,List.flatMap_nil,rows,pos,Nat.mul_zero,Nat.add_zero,orbit];exact ⟨fun _ _=>trivial,sx⟩
  | succ i ih=>
    let b:=orbit newton x s i;let p:=pos newton w ell e d i
    let m0:=rows 0 m (file newton w ell e a t d i)
    have prior:d≤p:=Nat.le_add_right _ _
    have next_:p≤next w ell e p:=Nat.le_add_right _ _
    have ax':rep f hm degree m0 a x:=unchanged f hm degree x ih.1 aEnd ax
    have tc':tableHolds m0 e t (table (n:=n) f w):=table_keep _ m m0 ih.1 tEnd tc
    have grow:file newton w ell e a t d (i+1)=file newton w ell e a t d i++block newton w ell e a t p:=by
      simp only [file,List.range_succ,List.flatMap_append,List.flatMap_singleton,p]
    dsimp only;rw [grow,rows_append]
    cases newton
    · obtain ⟨saved,done_⟩:=PermissionJetSeedRound.executed f hm degree m0 a t p x b (aEnd.trans prior) (tEnd.trans prior) ax' ih.2 tc'
      have after:pos false w ell e d (i+1)=next w ell e (next w ell e p):=by unfold p pos next jump;simp only [Bool.false_eq_true,if_false];ring
      rw [after];exact ⟨fun j hj=>(saved j (hj.trans_le (prior.trans next_))).trans (ih.1 j hj),done_⟩
    · obtain ⟨saved,done_⟩:=PermissionJetNewtonRound.executed f hm degree m0 a t p x b (aEnd.trans prior) (tEnd.trans prior) ax' ih.2 tc'
      have after:pos true w ell e d (i+1)=next w ell e (next w ell e (next w ell e (next w ell e p))):=by unfold p pos next jump;simp only [if_true];ring
      rw [after];exact ⟨fun j hj=>(saved j (hj.trans_le (prior.trans next_))).trans (ih.1 j hj),done_⟩

#print axioms run_
end Paper7.PermissionJetInverseLoop
