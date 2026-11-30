import Paper7.AlgebraPermissionExposedEnvelopeCore
import Paper7.AlgebraPermissionTransferRawSize

/-! The true unpadded oracle transcript, including every terminator,
has polynomial size in the charged original source. This bound covers
all public precision choices and the compact, empty cases. -/
namespace Paper7.PermissionExposedEnvelopeBudget
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedGeometry PermissionExposedNamedIncidence
  PermissionExposedEnvelopeFields PermissionExposedEnvelopeCore PermissionTransferRank PermissionTransferTables
  PermissionExposedResponseSource CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable

def capacity (p P dt a:ℕ):=PermissionExposedOrderedRaw.bound a a a p P dt+205*((a+3)^3)^2
def fee (p P dt a:ℕ):=a+1+(a+2*((a+3)^3*(capacity p P dt a+1)))
theorem polynomial (p P dt:ℕ):PolyBound (fee p P dt):=by
  let X:PolyBound (fun x:ℕ=>x):=PolyBound.identity
  have h:PolyBound (fun a=>PermissionExposedOrderedRaw.height a a a):=
    PolyBound.mul (PolyBound.constant _) (PolyBound.add (PolyBound.add (PolyBound.add X X) (PolyBound.constant 2))
      (PolyBound.mul (PolyBound.add (PolyBound.mul (PolyBound.constant 36) X) (PolyBound.constant 2)) X))
  have bound:PolyBound (fun a=>PermissionExposedOrderedRaw.bound a a a p P dt):=
    PolyBound.add (PolyBound.constant _) (PolyBound.mul (PolyBound.mul (PolyBound.constant 8)
      (PolyBound.mul (PolyBound.constant 3) h)) (PolyBound.add h (PolyBound.constant 1)))
  have cub:PolyBound (fun a:ℕ=>(a+3)^3):=PolyBound.pow (PolyBound.add X (PolyBound.constant 3)) 3
  have cap:PolyBound (capacity p P dt):=PolyBound.add bound (PolyBound.mul (PolyBound.constant 205) (PolyBound.pow cub 2))
  exact PolyBound.add (PolyBound.add X (PolyBound.constant 1)) (PolyBound.add X (PolyBound.mul (PolyBound.constant 2)
    (PolyBound.mul cub (PolyBound.add cap (PolyBound.constant 1)))))

theorem monotone (n m h p P dt a:ℕ) (nx:n≤a) (mx:m≤a) (hx:h≤a):
    PermissionExposedOrderedRaw.bound n m h p P dt≤PermissionExposedOrderedRaw.bound a a a p P dt:=by
  let a0:=PermissionExposedOrderedRaw.height n m h;let a1:=PermissionExposedOrderedRaw.height a a a
  have H:a0≤a1:=by
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add nx mx) 2)
      (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 36 hx) 2) hx)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 3 H)) (Nat.add_le_add_right H 1)) _

variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
theorem bits (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt a:ℕ)
    (vars:n≤a) (bytes:(write F).length≤a):
    (wrap F (tail F geo full j p P dt)).length≤fee p P dt a:=by
  let L:=(write F).length;let r:=nrow h;let S_:=S F p P dt
  have original:=PermissionIndexedFile.length F
  have occ:OrdinaryPermissions.lengthSum F=h:=(PermissionDiagonalOrder.measured F).symm
  rw [occ] at original
  have hFee:h≤h*(width n F.length+2):=Nat.le_mul_of_pos_right _ (by omega)
  have hFit:h≤a:=by omega
  have mFit:F.length≤a:=by omega
  have big: (h+3)^3≤(a+3)^3:=Nat.pow_le_pow_left (by omega) _
  have lim:=PermissionTransferRawSize.sizes h
  have rFit:r≤(a+3)^3:=lim.1.trans big
  have sFit:S_≤capacity p P dt a:=Nat.add_le_add (monotone _ _ _ _ _ _ a vars mFit hFit)
    (lim.2.2.2.trans (Nat.mul_le_mul_left 205 (Nat.pow_le_pow_left big _)))
  have total:(tail F geo full j p P dt).length≤2*((a+3)^3*(capacity p P dt a+1)):=by
    by_cases stop:early F
    · rw [tail,if_pos stop];exact Nat.zero_le _
    · let xs:=PermissionExposedNamedReply.replies F geo full j p P dt
      have fits:∀i<r,(xs i).length≤S_:=by
        intro i hi;have bound:=PermissionExposedResponseSource.capacity F geo full j p P dt i hi
        rwa [answers,if_neg stop] at bound
      have sum_:=PermissionExposedResponseTokens.bound xs r S_ fits r le_rfl
      rw [tail,if_neg stop,PermissionExposedResponseTokens.wire,PermissionExposedPairStream.raw_length]
      exact Nat.mul_le_mul_left 2 (sum_.trans (Nat.mul_le_mul rFit (Nat.add_le_add_right sFit 1)))
  rw [PermissionExposedEnvelopeFields.size];exact Nat.add_le_add (Nat.add_le_add_right bytes 1) (Nat.add_le_add bytes total)

theorem compact (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ)
    (vars:n≤(write F).length):(wrap F (tail F geo full j p P dt)).length≤fee p P dt (write F).length:=
  bits F geo full j p P dt _ vars le_rfl

theorem declared (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):
    (wrap F (tail F geo full j p P dt)).length≤fee p P dt (PermissionExposedAutomaticLayout.source F).1:=by
  apply bits;all_goals rw [PermissionExposedAutomaticLayout.input_length];omega

#print axioms polynomial
#print axioms compact
#print axioms declared
end Paper7.PermissionExposedEnvelopeBudget
