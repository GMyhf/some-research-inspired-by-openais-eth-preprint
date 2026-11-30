import ClauseNumberedColumns

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence

def cubeAxis (r : Nat) : Cube r ≃ Fin (2^r) :=
  (Equiv.piCongrRight (fun _ : Fin r=>bitF2.symm)).trans (wordRank r)

theorem cubeAxis_repr {r : Nat} (v : Cube r) :
    (cubeAxis r v).val=cubeNumber v := rfl

def basisOneSide (m B : Nat) :=
  2^dimension m B * localRows m B

def oneSideAxis (m B : Nat) :
    Cube (dimension m B) × Fin (localRows m B) ≃ Fin (basisOneSide m B) :=
  (Equiv.prodCongr (cubeAxis _) (Equiv.refl _)).trans finProdFinEquiv

/-- Numeric order chosen for serializing the original row-index type. The
logical source uses all rows, so no ordering of an arbitrary Fintype
enumeration is assumed. -/
def basisAxis (m B : Nat) :
    Rows m B ≃ Fin (basisOneSide m B + basisOneSide m B) :=
  (Equiv.sumCongr (oneSideAxis m B) (oneSideAxis m B)).trans finSumFinEquiv

theorem oneSide_repr {m B : Nat}
    (v : Cube (dimension m B)) (row : Fin (localRows m B)) :
    (oneSideAxis m B (v,row)).val=row.val+localRows m B*cubeNumber v := rfl

theorem row_order_exhaustive (m B : Nat) (r : Rows m B) :
    r ∈ List.ofFn (basisAxis m B).symm := by
  rw [List.mem_ofFn]
  exact ⟨basisAxis m B r, (basisAxis m B).symm_apply_apply r⟩

#print axioms cubeAxis_repr
#print axioms oneSide_repr
#print axioms row_order_exhaustive
end SharpETH.GeneralSender.ClauseBank
