import Paper7.AlgebraPermissionJetRingOne
import Paper7.NativeBinaryMemory
import Paper7.NativeBinaryBitwise

namespace Paper7.CircuitBlocks.Boundary.Scalar
open NativeBinary FinitePrecision NativeFinite MainReconstruction PermissionJetRingRegisters
  PermissionCompanionPolynomial PermissionJetRingOne PermissionJetSeedFile Polynomial
open scoped Polynomial

def word (p ell e x:ℕ):List Bool:=
  List.ofFn (fun j:Fin (p*(ell*e))=>if j.val<p then x.testBit j.val else false)

theorem length (p ell e x:ℕ):(word p ell e x).length=p*(ell*e):=List.length_ofFn

theorem cell (p ell e x:ℕ) (j:ℕ) (hj:j<p*(ell*e)):
    memory (word p ell e x) j=if j<p then x.testBit j else false:=by
  rw [memory_at _ ⟨j,by rw [length];exact hj⟩];simp [word]

theorem window (p ell e x s:ℕ) (inside:s<ell*e):
    view (memory (word p ell e x)) (p*s) p=encode p (if s=0 then (x:Word p) else 0):=by
  let m:=memory (word p ell e x)
  have room:p*s+p≤p*(ell*e):=by simpa [Nat.mul_succ] using Nat.mul_le_mul_left p inside
  by_cases zero:s=0
  · rw [if_pos zero,encode_cast];apply (low_at ..).2;intro i
    rw [cell _ _ _ _ _ (by have:=i.isLt;omega),zero,Nat.mul_zero,Nat.zero_add,if_pos i.isLt]
  · rw [if_neg zero,show (0:Word p)=(0:ℕ) by simp,encode_cast];apply (low_at ..).2;intro i
    have below:p≤p*s:=Nat.le_mul_of_pos_right _ (by omega)
    rw [cell _ _ _ _ _ (by have:=i.isLt;omega),if_neg (by omega)];simp

theorem nat_entry (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {p ell:ℕ} (q:Fin ell) (i:Fin (n+1)) (x:ℕ):
    array f hm degree (x:AlgebraWord f p ell) q i=if q.val*(n+1)+i.val=0 then (x:Word p) else 0:=by
  have zero:array f hm degree (0:AlgebraWord f p ell) q i=0:=by
    have h:=linear_value f hm degree false (1:AlgebraWord f p ell) 1 q i
    simpa [act,PermissionJetLinearCells.readOp] using h.symm
  induction x with
  | zero=>simp [zero]
  | succ x ih=>
    have a:=linear_value f hm degree true (x:AlgebraWord f p ell) 1 q i
    rw [unit_entry,ih] at a
    simp only [act,if_true,PermissionJetLinearCells.readOp] at a
    rw [Nat.cast_succ,←a,digits];split_ifs <;>simp

theorem coordinates (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (p ell x:ℕ) (q:Fin ell) (i:Fin (n+1)):
    view (memory (word p ell (n+1) x)) (p*(q.val*(n+1)+i.val)) p=
      encode p (coord (basis f hm degree) p (readJet ell q (x:AlgebraWord f p ell)) i):=by
  rw [←component,nat_entry];exact window p ell (n+1) x _ (PermissionCoordinateGrid.address_lt _ _ _ _ q.isLt i.isLt)

end Paper7.CircuitBlocks.Boundary.Scalar
#print axioms Paper7.CircuitBlocks.Boundary.Scalar.coordinates

