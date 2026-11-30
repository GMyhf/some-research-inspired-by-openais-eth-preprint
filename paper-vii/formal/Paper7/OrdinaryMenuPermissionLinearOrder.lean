import Paper7.OrdinaryMenuPermissionMatrix
import Paper7.OrdinaryMenuLiteralGraph

/-! The original signed matrix has enough actually declared variables to
reach any fixed linear-layout threshold by choosing the original source
matrix order large. The conclusion uses the level of its real signed CNF. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open OrdinaryMenuPublic OrdinaryMenuPublic.LiteralFiles
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw

theorem declared_names (j:Job) (large:2≤j.d+1) : j.d+1≤(formula j).n:=by
  rcases j with ⟨d,K,clock,x,size_,s,live⟩
  subst K
  let p:OrderedExtents.Input:=⟨d,s⟩
  exact p.large_names large

theorem linear_level (j:Job) (e:ℕ) (large:2≤j.d+1) (height:2^e≤j.d+1) : e≤lam (formula j):=by
  let p:=formula j
  have count_:2^e≤p.n:=height.trans (declared_names j large)
  have room:=(PermissionUniversalSchedule.sizes (s0 p) (length_ p)).2.1
  have floor_:p.n≤64*PermissionUniversalSchedule.input (s0 p) (length_ p):=by
    unfold s0 PermissionUniversalSchedule.input
    omega
  exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp ((count_.trans floor_).trans room)

namespace Matrix
theorem graph_level (p:Graph) (e:ℕ) (large:2≤p.n) (height:2^e≤p.n):e≤lam (formula (actual p)):=by
  have growing:p.n≤(actual p).d+1:=by
    rw [order]
    exact Nat.le_add_right _ _
  exact linear_level (actual p) e (large.trans growing) (height.trans growing)
end Matrix

#print axioms declared_names
#print axioms linear_level
#print axioms Matrix.graph_level
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
