import Paper7.AlgebraPermissionLucasDiagonal

/-! Every source exponent in the explicit diagonal return port is
bounded by the number of actual filling columns and its 64 groups.
Its entire ordinary binary input is linear in the received word and
the original variable count. -/
namespace Paper7.PermissionLucasDiagonalFee
open Finset FinitePrecision DefinitionalCNF CNFCloning SourceFormula PermissionDiagonalGeometry PermissionDiagonalOriginal
  PermissionDiagonalSource PermissionUniversalAugmentedSize CircuitLanguages ReductionLanguages
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (j p:ℕ)
local notation "T" => PermissionUniversalWord.old (G F j) p
local notation "FC" => PermissionDiagonalChecks.FCol (gamma F j) (ids F j) (PermissionDiagonalPairing.all_ F j) (sideOwner (G F j)) T

theorem group (i:Fin 64):Fintype.card (FC i)≤mass_ F j:=by
  let map_:FC i↪Units F j:=⟨fun q=>.inr q.val,fun _ _ hh=>Subtype.ext (Sum.inr.inj hh)⟩
  have count:=counts F j
  have small:=Fintype.card_le_of_embedding map_
  omega

theorem exponents:b₃ F j p≤mass_ F j ∧ b₅ F j≤mass_ F j ∧ k₀ F j≤mass_ F j ∧
    PermissionDiagonalProbe.exterior F j p≤64*mass_ F j ∧ old F≤mass_ F j:=by
  let M:=mass_ F j
  have left:b₃ F j p≤M:=(Nat.sub_le ..).trans (group F j p _)
  have paid:=PermissionDiagonalOriginal.budget F j
  change 2*k₀ F j≤M ∧ 2*((j+1)*old F)≤M at paid
  have kfit:k₀ F j≤M:=by omega
  have t:b₅ F j≤k₀ F j:=Nat.le_add_left .. 
  have old_:old F≤(j+1)*old F:=Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨left,t.trans kfit,kfit,?_,by omega⟩
  unfold PermissionDiagonalProbe.exterior
  have h:(∑i:Fin 64,if i=gamma F j 0 then 0 else Fintype.card (FC i))≤∑_i:Fin 64,M:=by
    apply sum_le_sum;intro i _;split
    · exact Nat.zero_le _
    · exact group F j p i
  exact h.trans_eq (by simp [M])

theorem fee (n p H dt:ℕ) (x:Word (sourceWidth F j p H dt)) (full:Bool):
    let w:=sourceWidth F j p H dt
    let b:=if full then PermissionDiagonalProbe.exterior F j w+b₃ F j w else b₃ F j w
    (PermissionLucasPort.input w (n+2) (k₀ F j) b (b₅ F j) 0 (old F) n x).1≤
      (72*w+2*n+2)*8:=by
  let w:=sourceWidth F j p H dt
  obtain ⟨b3,b5,k,ext,edges⟩:=exponents F j w
  have high:8*mass_ F j<w:=PermissionDiagonalGeometry.precision F j p H dt
  have pos:0<w:=(Nat.zero_le _).trans_lt high
  let B:=if full then PermissionDiagonalProbe.exterior F j w+b₃ F j w else b₃ F j w
  have cb:B≤65*mass_ F j:=by dsimp only [B];split <;> omega
  change (PermissionLucasPort.input w (n+2) (k₀ F j) B (b₅ F j) 0 (old F) n x).1≤(72*w+2*n+2)*8
  rw [PermissionLucasPort.size _ _ _ _ _ _ _ _ _ pos];omega

#print axioms exponents
#print axioms fee
end Paper7.PermissionLucasDiagonalFee
