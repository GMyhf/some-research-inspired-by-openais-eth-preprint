import Paper7.AlgebraPermissionUniversalClause
import Paper7.AlgebraPermissionUniversalWord
import Paper7.FiniteThreshold

/-! A fixed-length witness count for the original physical scalar,
using a p-bit comparison at each true literal occurrence. The only
thresholds are the four public soft-edge entries, reduced modulo 2^p. -/
namespace Paper7.PermissionUniversalOccurrenceCount
open Finset DefinitionalCNF CNFCloning CNFPortNetwork PermissionUniversalSoft PermissionUniversalClause
  FiniteThreshold FinitePrecision
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (Q:Matrix Bool Bool ℤ)

def Good (y:Position F→Bool):Prop:=∀c:Fin F.length,ok F[c] (fun j=>y ⟨c,j⟩)=true

noncomputable def threshold (p:ℕ) (z:V→Bool) (y:Position F→Bool) (e:Position F):ℕ:=
  (Q (z (owner F e)) (y e):Word p).val

abbrev Witness (p k:ℕ):=(Fin k→Bool)×((z:V→Bool)×(y:{y:Position F→Bool // Good F y})×
  ((e:Position F)→{v:Fin p→Bool // number v<threshold F Q p z y.val e}))

omit [Fintype V] in
theorem hard (y:Position F→Bool):
    (∏c:Fin F.length,clauseTable (R:=ℤ) F c (fun e=>y e.val))=if Good F y then 1 else 0:=by
  by_cases h:Good F y
  · rw [if_pos h];apply prod_eq_one;intro c _
    exact if_pos (h c)
  · rw [if_neg h];unfold Good at h;push_neg at h
    obtain ⟨c,hc⟩:=h;apply prod_eq_zero (mem_univ c);exact if_neg hc

theorem exact (p k:ℕ):((Nat.card (Witness F Q p k):ℕ):Word p)=(((2:ℤ)^k*soft (formula F) Q:ℤ):Word p):=by
  classical
  change ((Nat.card ((Fin k→Bool)×((z:V→Bool)×(y:{y:Position F→Bool // Good F y})×
    ((e:Position F)→{v:Fin p→Bool // number v<threshold F Q p z y.val e}))):ℕ):Word p)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_sigma,PermissionUniversalClause.source]
  simp only [Fintype.card_sigma,Fintype.card_pi,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_sum,Int.cast_sum]
  congr 1;apply sum_congr rfl;intro z _
  rw [←sum_clause,hard_on z,Int.cast_sum]
  apply sum_congr rfl;intro y _
  rw [Nat.cast_prod,Int.cast_prod];apply prod_congr rfl;intro e _
  have fit:threshold F Q p z y.val e<2^p:=ZMod.val_lt _
  rw [←Nat.card_eq_fintype_card,threshold_count _ _ fit.le]
  exact ZMod.natCast_zmod_val _
where
  hard_on (z:V→Bool):(∑y:Position F→Bool,(∏c,clauseTable (R:=ℤ) F c (fun e=>y e.val))*
        ∏e:Position F,Q (z (owner F e)) (y e))=∑y:{y:Position F→Bool // Good F y},
          ∏e:Position F,Q (z (owner F e)) (y.val e):=by
    simp_rw [hard F]
    change (∑y:Position F→Bool,(if Good F y then (1:ℤ) else 0)*_)=_
    simp_rw [ite_mul,one_mul,zero_mul]
    rw [←sum_filter,←sum_subtype_eq_sum_filter,subtype_univ]

#print axioms exact
end Paper7.PermissionUniversalOccurrenceCount
