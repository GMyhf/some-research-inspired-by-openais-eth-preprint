import Paper7.CircuitBlocksD2MonomialContract

namespace Paper7.CircuitBlocks.Boundary.Monomial
open NativeIntegerMonomial NativeBinary MainReconstruction NativeFinite Polynomial
  PermissionCompanionPolynomial PermissionJetRingRegisters FinitePrecision
open scoped Polynomial

def tensor (p ell e q:ℕ) (z:ℤ):List Bool:=List.ofFn (fun k:Fin (p*(ell*e))=>
  decide (0<residue q z ∧ k.val=(p*e)*exponent q z))

theorem flat_unique (p e r i t a:ℕ) (inside:i<e) (bit:t<p):
    p*(r*e+i)+t=(p*e)*a ↔ r=a ∧ i=0 ∧ t=0:=by
  have rem:p*i+t<p*e:=by
    have step:p*i+t<p*(i+1):=by rw [Nat.mul_succ];omega
    exact step.trans_le (Nat.mul_le_mul_left p inside)
  have flatten:p*(r*e+i)+t=(p*e)*r+(p*i+t):=by ring
  rw [flatten]
  constructor
  · intro eq
    have div:((p*e)*r+(p*i+t))/(p*e)=r:=by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt rem,Nat.zero_add]
    have pos:0<p*e:=by omega
    rw [eq,Nat.mul_div_cancel_left a pos] at div
    subst a
    have sum:p*i+t=0:=by omega
    have zero:p*i=0:=by omega
    exact ⟨rfl, (Nat.mul_eq_zero.mp zero).resolve_left (by omega),by omega⟩
  · rintro ⟨rfl,rfl,rfl⟩;simp

theorem tensor_coordinates (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (p ell q:ℕ) (z:ℤ) (r:Fin ell) (i:Fin (n+1)):
    view (memory (tensor p ell (n+1) q z)) (p*(r.val*(n+1)+i.val)) p=
      encode p (coord (basis f hm degree) p (readJet ell r (localJet f p ell q z)) i):=by
  let a:=exponent q z;let base:=p*(r.val*(n+1)+i.val)
  have address:r.val*(n+1)+i.val<ell*(n+1):=PermissionCoordinateGrid.address_lt _ _ _ _ r.isLt i.isLt
  have end_:base+p≤p*(ell*(n+1)):=by simpa only [base,Nat.mul_succ] using Nat.mul_le_mul_left p address
  have cell (j:Fin p):memory (tensor p ell (n+1) q z) (base+j.val:ℕ)=
      decide (0<residue q z ∧ r.val=a ∧ i.val=0 ∧ j.val=0):=by
    have bound:base+j.val<(tensor p ell (n+1) q z).length:=by rw [tensor,List.length_ofFn];have:=j.isLt;omega
    rw [memory_at _ ⟨_,bound⟩];simp only [tensor,List.get_ofFn]
    change decide (0<residue q z ∧ p*(r.val*(n+1)+i.val)+j.val=(p*(n+1))*a)=_
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_iff]
    exact and_congr_right' (flat_unique _ _ _ _ _ _ i.isLt j.isLt)
  rw [local_coordinate f hm degree]
  by_cases on_:0<residue q z ∧ r.val=a ∧ i.val=0
  · rw [if_pos on_,show (1:Word p)=(1:ℕ) by simp,encode_cast]
    apply (low_at ..).2;intro j;rw [cell]
    apply Bool.eq_iff_iff.mpr
    simp [on_.1,on_.2.1,on_.2.2,Nat.testBit_one_eq_true_iff_self_eq_zero]
  · rw [if_neg on_,show (0:Word p)=(0:ℕ) by simp,encode_cast]
    apply (low_at ..).2;intro j;rw [cell]
    have never:¬(0<residue q z ∧ r.val=a ∧ i.val=0 ∧ j.val=0):=fun h=>on_ ⟨h.1,h.2.1,h.2.2.1⟩
    rw [decide_eq_false never,Nat.zero_testBit]

end Paper7.CircuitBlocks.Boundary.Monomial
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.tensor_coordinates

