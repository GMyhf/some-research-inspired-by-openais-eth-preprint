import Paper7.AlgebraPermissionUniversalAuxPorts
import Paper7.AlgebraPermissionUniversalRowForm

/-! Pointwise values of all variable-copy tensors on the augmented
literal list. Each auxiliary variable has exactly its two designated
real occurrences. An unused original variable still has its two spins. -/
namespace Paper7.PermissionUniversalAuxVariables
open DefinitionalCNF CNFCloning PermissionUniversalAux PermissionUniversalChain PermissionUniversalAuxCNF
  PermissionUniversalAuxPorts PermissionUniversalRowForm
open Finset
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) (c:ℕ) (x:Position (actual F c)→Bool)

theorem indicator {P Q:Prop} (a:Decidable P) (b:Decidable Q) (eq:P↔Q):
    @ite ℤ P a 1 0=@ite ℤ Q b 1 0:=by
  cases a <;> cases b <;> simp_all

theorem original (v:V):copy (owner (actual F c)) x (.inl v)=
    copy (owner F) (fun e=>x (wires F c (e,none))) v:=by
  rw [change_ports (wires F c)];unfold PermissionUniversalRowForm.copy
  apply sum_congr rfl;intro b _;apply indicator
  constructor
  · intro h e he;exact h (e,none) ((core F c e).trans (congrArg Sum.inl he))
  · intro h q;rcases q with ⟨e,_|⟨i,s⟩⟩
    · intro he;exact h e (Sum.inl.inj ((core F c e).symm.trans he))
    · obtain ⟨⟨j,a⟩,rfl⟩:=(pair c).surjective i
      intro he;have bad:positive F c (e,j) a=Sum.inl v:=(owner_aux F c e j a s).symm.trans he
      contradiction

theorem two (u v:Bool):(∑b:Bool,if u=b ∧ v=b then (1:ℤ) else 0)=if u=v then 1 else 0:=by
  cases u <;> cases v <;> decide

theorem auxiliary (e:Position F) (j:Fin c) (s:Bool):
    copy (owner (actual F c)) x (positive F c (e,j) s)=
    if x (wires F c (e,some (pair c (j,s),false)))=x (wires F c (e,some (pair c (j,s),true))) then 1 else 0:=by
  rw [change_ports (wires F c),←two];unfold PermissionUniversalRowForm.copy
  apply sum_congr rfl;intro b _;apply indicator
  constructor
  · intro h;exact ⟨h _ (owner_aux F c e j s false),h _ (owner_aux F c e j s true)⟩
  · intro h q;rcases q with ⟨e',_|⟨i,t⟩⟩
    · intro he;have bad:Sum.inl (owner F e')=positive F c (e,j) s:=(core F c e').symm.trans he;contradiction
    · obtain ⟨⟨j',s'⟩,rfl⟩:=(pair c).surjective i
      intro he
      have same:((e',j'),s')=((e,j),s):=Sum.inr.inj ((owner_aux F c e' j' s' t).symm.trans he)
      obtain ⟨p,rfl⟩:=Prod.mk.inj same
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj p
      cases t;exact h.1;exact h.2

#print axioms original
#print axioms auxiliary
end Paper7.PermissionUniversalAuxVariables
