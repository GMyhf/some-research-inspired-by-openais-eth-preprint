import Paper7.AlgebraPermissionHighPieces

/-! Passing to the requested count bit is performed entry by entry on
the real physical grid. A unit minor also forces the two side-index maps
to be injective. -/
namespace Paper7.PermissionHighMatrix
open PermissionFourDeterminant PermissionBalancedCut PermissionHighBit
open scoped Matrix Classical

theorem parity (a:ℕ):((a.testBit 0).toNat:ZMod 2)=(a:ZMod 2):=by
  let eq:(a.testBit 0).toNat=a%2:=by
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;> simp [Nat.testBit_zero,h]
  rw [eq,ZMod.natCast_mod]

variable {k N K:ℕ}(C:Fin N×Fin N→Bool)(root:Fin N)(copy:Fin K)
abbrev Index (k:ℕ):=Fin k→Bool
noncomputable def bitTable (j:ℕ)(L:Index k→Side C false)(R:Index k→Side C true):Matrix (Index k) (Index k) (ZMod 2):=
  fun x y=>((value root copy (fill C (L x) (R y)) .soft).testBit j).toNat

theorem proper (j:ℕ)(L:Index k→Side C false)(R:Index k→Side C true)
    (det:(bitTable C root copy j L R).det=1):
    Function.Injective L ∧ Function.Injective R ∧ (bitTable C root copy j L R).rank=2^k:=by
  let M:=bitTable C root copy j L R
  have nonzero:M.det≠0:=by rw [show M.det=1 from det];exact one_ne_zero
  refine ⟨fun x y eq=>by
    by_contra ne;apply nonzero;apply Matrix.det_zero_of_row_eq ne;funext z;dsimp only [M,bitTable]
    rw [eq],fun x y eq=>by
    by_contra ne;apply nonzero;apply Matrix.det_zero_of_column_eq ne;intro z;dsimp only [M,bitTable]
    rw [eq],?_⟩
  have u: IsUnit M:= (Matrix.isUnit_iff_isUnit_det _).mpr (show IsUnit M.det from det ▸ isUnit_one)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Matrix.rank_of_isUnit M u

theorem from_counts (j:ℕ)(L:Index k→Side C false)(R:Index k→Side C true)
    (labels:Fin k→Colors)(mixed:∀b c,∃h i,labels b h i=c)
    (count:∀x y,value root copy (fill C (L x) (R y)) .soft=multiplier j*∏b,number (labels b) (x b) (y b)):
    (bitTable C root copy j L R).det=1:=by
  let Z:=tensor (fun b=>local_ false (labels b))
  have det:Z.det=1:=det_tensor _ (fun b=>det_one false (labels b) (mixed b))
  have eq:bitTable C root copy j L R=(Int.castRingHom (ZMod 2)).mapMatrix Z:=by
    ext x y
    change ((((value root copy (fill C (L x) (R y)) .soft).testBit j).toNat:ℕ):ZMod 2)=_
    rw [count,shifted,parity]
    simp [Z,tensor,local_,sample,Matrix.map_apply]
  rw [eq,←RingHom.map_det,det,map_one]

#print axioms proper
#print axioms from_counts
end Paper7.PermissionHighMatrix
