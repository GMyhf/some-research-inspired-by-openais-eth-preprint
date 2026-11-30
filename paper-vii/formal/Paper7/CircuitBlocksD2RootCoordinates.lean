import Paper7.CircuitBlocksD2MonomialContract
import Paper7.NativeD2ReplyFile

namespace Paper7.CircuitBlocks.Boundary.Monomial
open NativeIntegerMonomial NativeBinary MainReconstruction NativeFinite Polynomial
  PermissionCompanionPolynomial PermissionJetRingRegisters FinitePrecision
open scoped Polynomial

theorem first_nat (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (p x:ℕ):
    coord (basis f hm degree) p (x:NativeWords.Word (AdjoinRoot f) p) 0=(x:Word p):=by
  let K:=PermissionCoordinateAlgebra.coordinate (basis f hm degree) p 0
  have one:K 1=1:=by change coord (basis f hm degree) p 1 0=1;rw [PermissionJetRingOne.one_coord];rfl
  change K (x:NativeWords.Word (AdjoinRoot f) p)=(x:Word p)
  induction x with
  | zero=>simp
  | succ x ih=>rw [Nat.cast_succ,Nat.cast_succ,map_add,ih,one]

def firstWords (m:ℤ→Bool) (p ell rank:ℕ) (c:ℕ→ℕ):Prop:=
  ∀r<ell,view m (p*(r*rank)) p=BitStream.low p (c r) []

theorem root_first (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ) (m:ℤ→Bool)
    (actual:∀(j:Fin (1+v*(q-2))) (i:Fin (n+1)),view m ((M+1)*(j.val*(n+1)+i.val)) (M+1)=
      encode (M+1) (coord (basis f hm degree) (M+1)
        (readJet _ j (∑x,∏u,localJet f (M+1) (1+v*(q-2)) q (weights u x))) i)):
    firstWords m (M+1) (1+v*(q-2)) (n+1) (NativeD2ReplyInteger.histogram weights q):=by
  intro r hr
  have row:=actual ⟨r,hr⟩ 0
  simp only [Fin.val_zero,Nat.add_zero,root_coefficient f (M+1) q prime weights,first_nat f hm degree,encode_cast] at row
  rw [NativeD2ReplyInteger.histogram,dif_pos prime,NativePrimeHorner.originalCoefficients,dif_pos hr]
  exact row

end Paper7.CircuitBlocks.Boundary.Monomial
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.root_first

