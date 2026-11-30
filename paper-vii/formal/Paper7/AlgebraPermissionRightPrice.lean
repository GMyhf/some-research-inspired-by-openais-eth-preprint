import Paper7.AlgebraPermissionGroupCensus

/-! The exponent in the actual right-endpoint child and full probe is
a closed expression in the physical seat count and old edge count.
It is independent of tensors, clause signs, and packet tie choices. -/
namespace Paper7.PermissionRightPrice
open SourceSeats SourceFormula PermissionUniversalLayout PermissionUniversalSeats SubdivisionSpin
open scoped BigOperators Classical
noncomputable section
variable {E V R:Type} [Fintype E] [Fintype V] [CommRing R] {k b:ℕ}
variable (γ:Word (k+2) 64) (copies:E×Bool↪Copies b) (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "O" => groups γ copies own T
local notation "L" => packing γ copies own T
local notation "M" => Fintype.card (Seat (k+2) 64 b)
abbrev ports:(E⊕PermissionUniversalSeats.Units γ copies)×Bool ≃ Seat (k+2) 64 b:=
  (Equiv.sumProdDistrib ..).trans (positions γ copies)

theorem grouped (i:E⊕PermissionUniversalSeats.Units γ copies) (s:Bool):
    (cell (ports γ copies (i,s))).2 0= (O).cg i:=by
  cases i with
  | inl e=>change (cell (positions γ copies (.inl (e,s)))).2 0=γ 0;rw [old,cell_diag]
  | inr u=>cases s with
    | false=>rfl
    | true=>exact congrFun (columns γ copies u) 0

theorem owned (g:Fin 64):128*Fintype.card (Owned L O g)=M:=by
  exact PermissionGroupCensus.columns (ports γ copies) (O).cg (grouped γ copies own T) g

theorem exact_ (g:Fin 64):
    PermissionUniversalReturn.exponent γ copies own T g=M/128-(if g=γ 0 then Fintype.card E else 0):=by
  have h:=owned γ copies own T g
  unfold PermissionUniversalReturn.exponent
  have e:Fintype.card (Owned L O g)=M/128:=by omega
  rw [e]

theorem total:(∑g:Fin 64,PermissionUniversalReturn.exponent γ copies own T g)=M/2-Fintype.card E:=by
  have h:=owned γ copies own T (γ 0)
  have enough:=Fintype.card_le_of_embedding (PermissionUniversalReturn.privateCol γ copies own T)
  have bound:Fintype.card E≤M/128:=by omega
  have yes (g:Fin 64): (if g=γ 0 then Fintype.card E else 0)≤M/128:=by split <;> omega
  simp_rw [exact_ γ copies own T]
  have q:(∑g:Fin 64,((M/128-(if g=γ 0 then Fintype.card E else 0))+(if g=γ 0 then Fintype.card E else 0)))=
      ∑_g:Fin 64,M/128:=Finset.sum_congr rfl (fun i _=>Nat.sub_add_cancel (yes i))
  rw [Finset.sum_add_distrib] at q
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at q
  omega

#print axioms owned
#print axioms exact_
#print axioms total
end
end Paper7.PermissionRightPrice
