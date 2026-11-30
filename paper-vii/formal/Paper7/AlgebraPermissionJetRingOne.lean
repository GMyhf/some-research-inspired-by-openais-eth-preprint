import Paper7.AlgebraPermissionJetRingRegisters
import Paper7.AlgebraPermissionJetSeedFile

/-! The first physical basis word of the constant unit is one, and
all the other degree/basis words are zero in the actual quotient. -/
namespace Paper7.PermissionJetRingOne
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision NativeFinite MainReconstruction
  PermissionCompanionPolynomial PermissionJetRingRegisters PermissionJetLinearCells PermissionJetSeedFile
  PermissionJetProductCell Polynomial
open scoped Polynomial
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)

theorem one_coord (w:ℕ) (k:Fin (n+1)):coord (basis f hm degree) w 1 k=if k.val=0 then 1 else 0:=by
  let B:=basis f hm degree
  have b0:B 0=1:=by simpa only [Fin.val_zero,pow_zero] using powers f hm degree 0
  rw [←map_one (NativeWords.reduce (AdjoinRoot f) w),coord_reduce]
  change TruncatedProbeMenu.reduce w (B.repr 1 k)=_
  rw [←b0,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases zero:k=0
  · subst k;simp
  · have v:k.val≠0:=fun h=>zero (Fin.ext h)
    simp [Ne.symm zero,v]

theorem unit_entry {w ell:ℕ} (r:Fin ell) (k:Fin (n+1)):
    array f hm degree (1:AlgebraWord f w ell) r k=digits w (r.val*(n+1)+k.val):=by
  rw [component,←map_one (takeJet ell),read_take,Polynomial.coeff_one]
  by_cases hr:r.val=0
  · rw [if_pos hr,one_coord,hr,Nat.zero_mul,Nat.zero_add,digits]
  · have positive:0<r.val*(n+1):=Nat.mul_pos (by omega) (by omega)
    rw [if_neg hr,←map_zero (NativeWords.reduce (AdjoinRoot f) w),coord_reduce]
    simp only [map_zero,Finsupp.zero_apply,digits,if_neg (show r.val*(n+1)+k.val≠0 by omega)]

theorem initialized (w ell z d:ℕ) (m:ℤ→Bool) (room:z+w≤d):
    let out:=rows 0 m (PermissionJetSeedFile.full w (ell*(n+1)) z d)
    (∀j:ℕ,j<z → out j=m j) ∧ rep f hm degree out d (1:AlgebraWord f w ell):=by
  obtain ⟨saved,values⟩:=PermissionJetSeedFile.effect w (ell*(n+1)) z d m room
  refine ⟨saved,?_⟩;intro r k hr hk
  exact (values (r*(n+1)+k) (PermissionCoordinateGrid.address_lt _ _ _ _ hr hk)).trans
    (congrArg (encode w) (unit_entry f hm degree ⟨r,hr⟩ ⟨k,hk⟩).symm)
#print axioms unit_entry
#print axioms initialized
end Paper7.PermissionJetRingOne
