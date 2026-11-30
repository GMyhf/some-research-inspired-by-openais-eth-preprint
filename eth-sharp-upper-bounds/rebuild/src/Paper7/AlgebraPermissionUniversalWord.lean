import Paper7.AlgebraPermissionUniversalReturn
import Paper7.AlgebraPermissionUniversalFormula
import Paper7.AlgebraPermissionUniversalSize

/-! The actual nominal word of the completed ordinary CNF group
recovers the model count through the signed right-endpoint decoder. -/
namespace Paper7.PermissionUniversalWord
open Finset SourceFormula CNFCloning DefinitionalCNF PermissionUniversalLocal
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V]
variable (F:CNF V) {p k r b:ℕ} (γ:SourceSeats.Word (k+2) r) (copies:Position F×Bool ↪ SourceSeats.Copies b)

noncomputable def old (p:ℕ):OrdinaryMenu.Tensors (sideOwner F) (FinitePrecision.Word p):=
  fun v z=>((physicalTable F (fun _ _=>(1:ℤ)) v z:ℤ):FinitePrecision.Word p)

omit [Fintype V] [DecidableEq V] in
theorem actual_old (v:Nodes F) (z:{e:Position F×Bool // sideOwner F e=v}→Bool):
    old F p v z=physicalTable F (fun _ _=>(1:FinitePrecision.Word p)) v z:=by
  cases v <;> simp [old,physicalTable,WireCopies.table,CNFPortNetwork.clauseTable]

noncomputable def power (p:ℕ):ℕ:=PermissionUniversalReturn.exponent γ copies (sideOwner F) (old F p) (γ 0)
noncomputable def child (n p:ℕ):FinitePrecision.Word p:=PermissionUniversalReturn.value (n:=n)
  γ copies (sideOwner F) (old F p) (γ 0)

omit [DecidableEq V] in
theorem nominal (n:ℕ):child F γ copies n p=
  (((2:ℤ)^(power F γ copies p)*PermissionUniversalSoft.soft (PermissionUniversalSoft.formula F)
    (PermissionUniversalSoft.edge (PermissionUniversalRight.coeff (k+2))):ℤ):FinitePrecision.Word p):=by
  rw [child,PermissionUniversalReturn.child γ copies (sideOwner F) (old F p) (TruncatedProbeMenu.reduce p)]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  let φ:=Int.castRingHom (FinitePrecision.Word p)
  change (2:FinitePrecision.Word p)^_ * _= (2:FinitePrecision.Word p)^_ * φ _
  congr 1
  rw [PermissionUniversalSoft.mapped]
  apply congrArg₂ PermissionUniversalSoft.soft
  · funext z;simp [weights,old,PermissionUniversalSoft.formula,φ]
  · funext a b;exact (PermissionUniversalSoft.maps φ _ a b).symm

theorem recovers (n:ℕ) (used:Function.Surjective (owner F))
    (mass:0<Fintype.card (SourceSeats.Seat (k+2) r b)) (fit:Fintype.card V+1≤2^(k+2))
    (width:8*Fintype.card (SourceSeats.Seat (k+2) r b)<p):
    PermissionUniversalDecode.read (k+2) (power F γ copies p) p (child F γ copies n p)=
      (Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  rw [nominal]
  let M:=Fintype.card (SourceSeats.Seat (k+2) r b)
  have packets:=PermissionUniversalSize.packets γ copies
  have cols:=PermissionUniversalSize.group_columns γ copies (sideOwner F) (old F p) (γ 0)
  apply PermissionUniversalFormula.original F used (k+2) (power F γ copies p) M p _ packets (by omega) mass width fit
  · exact (Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans cols

#print axioms actual_old
#print axioms nominal
#print axioms recovers
end Paper7.PermissionUniversalWord
