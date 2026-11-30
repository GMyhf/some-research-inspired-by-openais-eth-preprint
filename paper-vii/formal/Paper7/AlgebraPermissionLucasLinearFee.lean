import Paper7.AlgebraPermissionLucasLinear
import Paper7.AlgebraPermissionUniversalLinearFile

/-! The public factors sent with a four-slot return fit in the
original charged input size. Every three/five factor counts a true
filler and every nineteen factor belongs to one private component. -/
namespace Paper7.PermissionLucasLinearFee
open DefinitionalCNF CNFCloning SourceFormula FinitePrecision PermissionUniversalLinearChild PermissionUniversalLinearGeometry
  PermissionUniversalLinearRanges PermissionUniversalAugmentedSize PermissionUniversalStrandOwners PermissionUniversalStrandCheck
  CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (n:ℕ) (g:Geometry F n) (p:ℕ)
local notation "P" => PermissionUniversalRealignedCNF.links F (pairs n)
local notation "T" => PermissionUniversalWord.old (aug F n) p
local notation "FC" => FCol P g.slot g.good (sideOwner (aug F n)) T g.row (column F n g) g.load (coherent F n g) (0:Fin 64)
theorem exponents (used:n≤old F):b3 F n g p≤m F n ∧ b5 F n g≤m F n ∧ k0 F n≤m F n ∧
    b19 F n≤m F n ∧ old F≤m F n:=by
  let U:=PermissionUniversalLinearFile.Units F n g
  let incl:FC↪U:=⟨fun a=>.inr a.val,fun _ _ eq=>Subtype.ext (Sum.inr.inj eq)⟩
  have all:=PermissionUniversalLinearFile.count_lines F n g
  change 2*Fintype.card U=m F n-m1 F n at all
  have fmax:Fintype.card FC≤m F n:=(Fintype.card_le_of_embedding incl).trans (by omega)
  let incl5:{u:Position F×PermissionUniversalAux.Target (2*pairs n) //Live P g.slot u}↪U:=
    ⟨fun a=>.inl a.val,fun _ _ eq=>Subtype.ext (Sum.inl.inj eq)⟩
  have f5:b5 F n g≤m F n:=(Fintype.card_le_of_embedding incl5).trans (by omega)
  have cap:=ranges F n used
  have m1bound:2*k0 F n≤m F n:=cap.2.2.1
  have paths:2*(length_ n*old F)≤m F n:=cap.2.1
  have factors:pairs n*old F≤length_ n*old F:=Nat.mul_le_mul_right _ (by unfold length_;omega)
  have old_:old F≤length_ n*old F:=Nat.le_mul_of_pos_left _ (by unfold length_;omega)
  exact ⟨(Nat.sub_le ..).trans fmax,f5,by omega,factors.trans (by omega),by omega⟩

theorem fee (used:n≤old F) (p publicH dt:ℕ) (x:Word (precision F n p publicH dt)):
    let w:=precision F n p publicH dt
    (PermissionLucasPort.input w (length_ n) (k0 F n) (b3 F n g w) (b5 F n g) (b19 F n) (old F) n x).1≤
      (7*w+2*n+3)*8:=by
  let w:=precision F n p publicH dt
  obtain ⟨b3_,b5_,k,b19_,edges⟩:=exponents F n g w used
  have high:8*m F n<w:=active F n p publicH dt
  have pos:0<w:=(Nat.zero_le _).trans_lt high
  have long: length_ n≤n+3:=(selected n).2.1
  change (PermissionLucasPort.input w (length_ n) (k0 F n) (b3 F n g w) (b5 F n g) (b19 F n) (old F) n x).1≤(7*w+2*n+3)*8
  rw [PermissionLucasPort.size _ _ _ _ _ _ _ _ _ pos];omega

#print axioms exponents
#print axioms fee
end Paper7.PermissionLucasLinearFee
