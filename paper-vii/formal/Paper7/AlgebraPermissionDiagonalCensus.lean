import Paper7.AlgebraPermissionGroupCensus
import Paper7.AlgebraPermissionDiagonalProbe

/-! A diagonal whole-packet layout has exactly M/128 columns in each
group. The non-filler columns, in-file groups and external factor of
three thus all have closed prices in the original dimensions. -/
namespace Paper7.PermissionDiagonalCensus
open SourceSeats PermissionDiagonalLayout SubdivisionSpin
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k b:ℕ}
  (γ:Word (k+2) 64) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "O" => groups γ ids align own T
local notation "L" => packing γ ids align own T
local notation "M" => Fintype.card (Seat (k+2) 64 b)
abbrev ports:(E⊕PermissionDiagonalSeats.Units γ ids)×Bool≃Seat (k+2) 64 b:=
  (Equiv.sumProdDistrib ..).trans (PermissionDiagonalSeats.positions γ ids align)
theorem grouped (i:E⊕PermissionDiagonalSeats.Units γ ids) (s:Bool):
    (cell (ports γ ids align (i,s))).2 0=(O).cg i:=by
  cases i with
  | inl e=>change (cell (PermissionDiagonalSeats.positions γ ids align (.inl (e,s)))).2 0=γ 0
           rw [old_cell]
  | inr u=>cases s with
    | false=>rfl
    | true=>exact congrFun (PermissionDiagonalSeats.columns γ ids align u) 0

theorem owned (g:Fin 64):128*Fintype.card (Owned L O g)=M:=
  PermissionGroupCensus.columns (ports γ ids align) (O).cg (grouped γ ids align own T) g

theorem fillers:Fintype.card (PermissionDiagonalChecks.FCol γ ids align own T (γ 0))=M/128-2*Fintype.card E:=by
  have cols:=owned γ ids align own T (γ 0)
  have num:=Nat.card_congr (PermissionDiagonalChecks.split γ ids align own T)
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sum] at num
  simp only [Nat.card_eq_fintype_card] at num
  have es:=Fintype.card_congr align
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool] at es
  omega

theorem outside (g:Fin 64) (ng:g≠γ 0):Fintype.card (PermissionDiagonalChecks.FCol γ ids align own T g)=M/128:=by
  have cols:=owned γ ids align own T g
  have same:=Fintype.card_congr (PermissionDiagonalOutside.col γ ids align own T g ng)
  omega
end

section Original
open DefinitionalCNF CNFCloning SourceFormula PermissionDiagonalGeometry PermissionDiagonalOriginal PermissionUniversalAugmentedSize
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (j p:ℕ)
local notation "A" => PermissionDiagonalPairing.all_ F j
local notation "T" => PermissionUniversalWord.old (G F j) p
local notation "h₁" => Fintype.card (Position (G F j))

theorem three_count:b₃ F j p=mass_ F j/128-2*h₁-b₅ F j:=by
  unfold b₃;rw [fillers]
  rw [PermissionDiagonalGeometry.seats F j]
theorem all_other:PermissionDiagonalProbe.exterior F j p=63*(mass_ F j/128):=by
  let B:=mass_ F j/128
  have f (g:Fin 64):(if g=gamma F j 0 then 0 else Fintype.card
      (PermissionDiagonalChecks.FCol (gamma F j) (ids F j) A (sideOwner (G F j)) T g))=
      (if g=gamma F j 0 then 0 else B):=by
    split
    · rfl
    · rename_i ne;rw [outside _ _ _ _ _ g ne,PermissionDiagonalGeometry.seats F j]
  unfold PermissionDiagonalProbe.exterior;simp_rw [f]
  rw [Finset.sum_ite];simp [Finset.filter_ne',Finset.card_erase_of_mem,B]

#print axioms three_count
#print axioms all_other
end
end Original
end Paper7.PermissionDiagonalCensus
