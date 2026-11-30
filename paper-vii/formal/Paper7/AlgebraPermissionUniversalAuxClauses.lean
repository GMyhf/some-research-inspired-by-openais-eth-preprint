import Paper7.AlgebraPermissionUniversalAuxPorts
import Paper7.AlgebraPermissionUniversalRowForm

/-! Each old signed clause, and the two negative unit clauses and one
mixed binary clause of an auxiliary pair, read their actual original
occurrence bits after the real incidence bijection. -/
namespace Paper7.PermissionUniversalAuxClauses
open Finset DefinitionalCNF CNFCloning PermissionUniversalAux PermissionUniversalChain PermissionUniversalAuxCNF
  PermissionUniversalAuxPorts PermissionUniversalRowForm PermissionUniversalIndexedCNF
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V X:Type} (F:CNF V) (c:ℕ)

def renameIndex (f:V→X) (D:Clause V):Fin D.length≃Fin (copyClause f D).length:=finCongr (by simp [copyClause])

theorem relabel (f:V→X) (D:Clause V) (b:Fin (copyClause f D).length→Bool):
    disj (copyClause f D) b=disj D (fun j=>b (renameIndex f D j)):=by
  unfold disj;apply if_congr _ rfl rfl;rw [ok_iff,ok_iff]
  have sign (j:Fin D.length):((copyClause f D)[renameIndex f D j]).2=D[j].2:=by simp [copyClause,renameIndex]
  constructor
  · rintro ⟨i,hi⟩;obtain ⟨j,rfl⟩:=(renameIndex f D).surjective i
    exact ⟨j,by rwa [sign] at hi⟩
  · rintro ⟨j,hj⟩;exact ⟨renameIndex f D j,by rwa [sign]⟩

variable (x:Position (actual F c)→Bool)
noncomputable def tested (q:Row F c):ℤ:=disj (cl F c q) (fun j=>x (ports (cl F c) ⟨q,j⟩))
noncomputable def readG (u:Copy F c) (q:Position gadget):Bool:=x (ports (cl F c) ((split F c) (.inr (u,q))))

theorem original (q:Fin F.length):tested F c x (.inl q)=disj F[q] (fun j=>x (wires F c (⟨q,j⟩,none))):=by
  unfold tested;change disj (copyClause Sum.inl F[q]) _=_
  rw [relabel];rfl

theorem aux (u:Copy F c) (q:Fin 3):tested F c x (.inr (u,q))=
    disj gadget[q] (fun j=>readG F c x u ⟨q,j⟩):=by
  unfold tested;change disj (copyClause (positive F c u) gadget[q]) _=_
  rw [relabel];rfl

theorem three (z:Position gadget→Bool):
    (∏q:Fin 3,disj gadget[q] (fun j=>z ⟨q,j⟩))=
      pin (z (place (false,false)))*binary (z (place (false,true))) (z (place (true,true)))*pin (z (place (true,false))):=by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  simp only [disj,PermissionUniversalClause.ok,List.ofFn_succ,List.ofFn_zero,List.any_cons,List.any_nil,id_eq,Bool.or_false]
  let a:=z (place (false,false))
  let u:=z (place (false,true))
  let v:=z (place (true,true))
  let b:=z (place (true,false))
  change (if (!a) then (1:ℤ) else 0)*((if (u || !v) then 1 else 0)*(if (!b) then 1 else 0))=pin a*binary u v*pin b
  cases a <;> cases u <;> cases v <;> cases b <;> decide

theorem at_aux (e:Position F) (j:Fin c) (s t:Bool):readG F c x (e,j) (place (s,t))=
    x (wires F c (e,some (pair c (j,s),t))):=by
  have h:incident F c (e,some (pair c (j,s),t))=.inr ((e,j),place (s,t)):=by simp [incident]
  change _=x (ports (cl F c) (split F c (incident F c _)));rw [h];rfl

#print axioms original
#print axioms three
#print axioms at_aux
end Paper7.PermissionUniversalAuxClauses
