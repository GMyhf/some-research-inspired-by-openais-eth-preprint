import Paper7.AlgebraPermissionExposedOriginalBudget
import Paper7.AlgebraPermissionExposedModelCount
import Paper7.AlgebraPermissionExposedOrderedPath
import Paper7.AlgebraPermissionTransferReadSource

/-! Apply the public integer interpolation identity directly to the
soft evaluations of the original retained clauses. The actual answers
of a chronologically numbered execution therefore satisfy the numeric
row schedule, without selecting an auxiliary witness layout. -/
namespace Paper7.PermissionExposedGridIdentity
open DefinitionalCNF CNFCloning Finset PermissionTransferRank PermissionTransferResponse
  PermissionTransferCramer PermissionUniversalSoft PermissionExposedUsed
  PermissionTransferReadSource PermissionTransferCombined PermissionTransferGramOriginal PermissionTransferTables
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable

private theorem same_card (A:Type) (a b:Fintype A):@Fintype.card A a=@Fintype.card A b:=by rw [Subsingleton.elim a b]

theorem weighted {V:Type} [Fintype V] (F:CNF V):
    let h:=Fintype.card (Position F)
    ∑u:Sample h,num h u*soft (formula F) (integer u)=den h*(Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  classical
  let h:=Fintype.card (Position F);let φ:=Int.castRingHom ℚ;let W:=formula F
  have eq (A:PermissionClausePath.M):φ (soft W A)=soft (fun z=>φ (W z)) (φ.mapMatrix A):=mapped φ W A
  have sampled (u:Sample h):φ (soft W (integer u))=soft (fun z=>φ (W z)) (point u):=
    (eq _).trans (congrArg (soft (fun z=>φ (W z))) (actual_grid u))
  have solved:=all_soft (theta h) (decoded h) (fun z=>φ (W z))
  have rhs:soft (fun z=>φ (W z)) 1=(Fintype.card {z:V→Bool // Holds F z}:ℚ):=by
    have one_:=eq 1;rw [map_one] at one_
    rw [←one_];simp [W,PermissionUniversalSoft.count,φ]
  rw [rhs] at solved;simp_rw [←sampled,theta,div_mul_eq_mul_div] at solved
  rw [←sum_div,div_eq_iff (show (den h:ℚ)≠0 by exact_mod_cast nonzero h)] at solved
  dsimp only;rw [mul_comm]
  simp only [W,φ,Int.coe_castRingHom] at solved
  exact_mod_cast solved

theorem bind {n:ℕ} (F:CNF (Fin n)) (h:ℕ) (size:h=Fintype.card (Position (trimmed F)))
    (Y:Sample h→ℤ)
    (reading:∀u:Sample h,Y u=soft (formula (trimmed F)) (integer u)):
    sum_ (nrow h) (ncol h) (row_ h) (target h) (data_ h Y)=den h*(PermissionExposedModelCount.core F:ℤ):=by
  subst h;rw [PermissionTransferReadSource.total];simp_rw [reading]
  have w:=weighted (trimmed F)
  apply w.trans
  apply congrArg (fun a:ℕ=>den _*(a:ℤ))
  apply same_card

theorem bounded {n:ℕ} (F:CNF (Fin n)):PermissionExposedModelCount.core F≤2^(Fintype.card (Position F)):=by
  let M:={z:Used F→Bool // Holds (trimmed F) z}
  have card:PermissionExposedModelCount.core F=Fintype.card M:=by apply same_card
  have sub:Fintype.card M≤Fintype.card (Used F→Bool):=Fintype.card_le_of_injective (fun z:M=>z.val) Subtype.val_injective
  rw [card];apply sub.trans
  rw [Fintype.card_fun,Fintype.card_bool];apply Nat.pow_le_pow_right (by decide)
  refine Eq.trans_le ?_ (used_count F);apply same_card

#print axioms weighted
#print axioms bind
#print axioms bounded
end Paper7.PermissionExposedGridIdentity
