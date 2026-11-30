import Paper7.AlgebraPermissionHighJoinLaw
import Paper7.AlgebraPermissionHighOuter
import Paper7.AlgebraPermissionHighWiring

/-! The left and right arrays of the lifted instance depend only on their
corresponding original input. All arcs outside the outer variable block
are fixed on both arrays, including the two new connecting arcs. -/
namespace Paper7.PermissionHighGrid
open HCSwitch CopyCuts PermissionHighPieces PermissionHighOuter PermissionFourTables PermissionBalancedCut
open scoped Classical
noncomputable section
variable {k n N K:ℕ}(fit:4*k≤n+1)(B:Piece)(e:(Fin (n+1)⊕B.V)≃Fin N)
  (C:Fin N×Fin N→Bool)
def color (p:Fin (n+1)×Fin (n+1)):Bool:=C (e (.inl p.1),e (.inl p.2))
def whole (x y:Fin k→Bool):Piece:=join (piece fit (color B e C) x y) B
def half (c:Bool)(z:Fin k→Bool):Side C c:=fun p=>PermissionHighWiring.bits (whole fit B e C z z) e p.val

theorem entry (x y:Fin k→Bool)(u v:Fin (n+1)⊕B.V):
    closed (whole fit B e C x y) u v=true ↔
    PermissionHighJoinLaw.law 0 (Fin.last n) B (piece fit (color B e C) x y).allow u v:=
  PermissionHighJoinLaw.entry 0 (Fin.last n) B _ u v

theorem split (x y:Fin k→Bool)(u v:Fin (n+1)⊕B.V):
    closed (whole fit B e C x y) u v=if C (e u,e v)
      then closed (whole fit B e C y y) u v else closed (whole fit B e C x x) u v:=by
  cases h:C (e u,e v) <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    apply Bool.eq_iff_iff.mpr <;>
    apply (entry fit B e C x y u v).trans <;> apply Iff.trans _ (entry fit B e C _ _ u v).symm <;>
    cases u <;> cases v <;> simp [PermissionHighJoinLaw.law,piece,table,color,h]

theorem assembly (x y:Fin k→Bool):
    fill C (half fit B e C false x) (half fit B e C true y)=PermissionHighWiring.bits (whole fit B e C x y) e:=by
  funext p
  have law:=split fit B e C x y (e.symm p.val.1) (e.symm p.val.2)
  rw [e.apply_symm_apply,e.apply_symm_apply] at law
  cases h:C p.val <;> simpa [fill,half,PermissionHighWiring.bits,h] using law.symm

theorem original (root:Fin N)(copy:Fin K)(large:2≤N)(x y:Fin k→Bool):
    value root copy (fill C (half fit B e C false x) (half fit B e C true y)) .soft =
      paths B*∏b,PermissionFourDeterminant.number (label (arena fit) (color B e C) b) (x b) (y b):=by
  rw [assembly,PermissionHighWiring.count _ _ _ _ large,whole,join_paths,PermissionHighOuter.count,Nat.mul_comm]

def layout {n N:ℕ}(B:Piece)(total:n+1+size B=N)(σ:Equiv.Perm (Fin N)):(Fin (n+1)⊕B.V)≃Fin N:=
  ((Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin B.V)).trans finSumFinEquiv).trans ((finCongr total).trans σ)

theorem layout_mixed (total:n+1+size B=N)(σ:Equiv.Perm (Fin N))(fitN:4*k≤N)(b:Fin k)(h:Bool)(j:Fin 3):
    label (arena fit) (color B (layout B total σ) C) b h j=label (ring fitN σ) C b h j:=rfl

#print axioms assembly
#print axioms original
#print axioms layout_mixed
end
end Paper7.PermissionHighGrid
