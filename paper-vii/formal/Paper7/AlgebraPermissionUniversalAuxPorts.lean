import Paper7.AlgebraPermissionUniversalAuxCNF

/-! Explicit port bijection for the augmented ordinary CNF.
Every old core port and each of the four signed auxiliary occurrences
is present once in the actual printed-list geometry. -/
namespace Paper7.PermissionUniversalAuxPorts
open DefinitionalCNF CNFCloning PermissionUniversalAux PermissionUniversalChain PermissionUniversalIndexedCNF PermissionUniversalAuxCNF
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) (c:ℕ)

def place:Bool×Bool≃Position gadget where
  toFun q:=match q with
    | (false,false)=>⟨⟨0,by decide⟩,⟨0,by decide⟩⟩
    | (false,true)=>⟨⟨1,by decide⟩,⟨0,by decide⟩⟩
    | (true,false)=>⟨⟨2,by decide⟩,⟨0,by decide⟩⟩
    | (true,true)=>⟨⟨1,by decide⟩,⟨1,by decide⟩⟩
  invFun q:=if q.1.val=0 then (false,false)
    else if q.1.val=2 then (true,false) else (decide (q.2.val=1),true)
  left_inv q:=by rcases q with ⟨s,t⟩;cases s <;> cases t <;> rfl
  right_inv q:=by
    rcases q with ⟨i,j⟩;change Fin 3 at i
    fin_cases i <;> fin_cases j <;> rfl

def split:(Position F⊕(Copy F c×Position gadget))≃Occ (cl F c) where
  toFun q:=match q with
    | .inl ⟨i,j⟩=>⟨.inl i,⟨j.val,by rw [cl,copyClause,List.length_map];exact j.isLt⟩⟩
    | .inr (p,⟨i,j⟩)=>⟨.inr (p,i),⟨j.val,by rw [cl,copyClause,List.length_map];exact j.isLt⟩⟩
  invFun q:=match q with
    | ⟨.inl i,j⟩=>.inl ⟨i,⟨j.val,by simpa [cl,copyClause] using j.isLt⟩⟩
    | ⟨.inr (p,i),j⟩=>.inr (p,⟨i,⟨j.val,by simpa [cl,copyClause] using j.isLt⟩⟩)
  left_inv q:=by rcases q with ⟨i,j⟩|⟨p,⟨i,j⟩⟩ <;> rfl
  right_inv q:=by rcases q with ⟨i|⟨p,i⟩,j⟩ <;> rfl

def incident:(Position F×Inc (2*c))≃(Position F⊕(Copy F c×Position gadget)) where
  toFun q:=match q with
    | (e,none)=>.inl e
    | (e,some (i,t))=>let a:=(pair c).symm i;.inr ((e,a.1),place (a.2,t))
  invFun q:=match q with
    | .inl e=>(e,none)
    | .inr ((e,j),t)=>let a:=place.symm t;(e,some (pair c (j,a.1),a.2))
  left_inv q:=by
    rcases q with ⟨e,_|⟨i,t⟩⟩
    · rfl
    · obtain ⟨⟨j,s⟩,rfl⟩:=(pair c).surjective i
      simp
  right_inv q:=by
    rcases q with e|⟨⟨e,j⟩,t⟩
    · rfl
    · obtain ⟨⟨s,t⟩,rfl⟩:=place.surjective t;simp

noncomputable def wires:(Position F×Inc (2*c))≃Position (actual F c):=(incident F c).trans ((split F c).trans (ports (cl F c)))

theorem core (e:Position F):
    owner (actual F c) (wires F c (e,none))=Sum.inl (owner F e):=by
  change ((actual F c)[(wires F c (e,none)).1][(wires F c (e,none)).2]).1=_
  change ((file (cl F c))[(ports _ (split F c (.inl e))).1][(ports _ (split F c (.inl e))).2]).1=_
  rw [at_port];simp [split,cl,copyClause,owner]

theorem owner_aux (e:Position F) (j:Fin c) (s t:Bool):
    owner (actual F c) (wires F c (e,some (pair c (j,s),t)))=positive F c (e,j) s:=by
  have ht:incident F c (e,some (pair c (j,s),t))=.inr ((e,j),place (s,t)):=by simp [incident]
  change ((file (cl F c))[(ports _ (split F c (incident F c _))).1][(ports _ (split F c (incident F c _))).2]).1=_
  rw [ht,at_port];cases s <;> cases t <;> rfl

theorem measured:Fintype.card (Position (actual F c))=(4*c+1)*Fintype.card (Position F):=by
  rw [←Fintype.card_congr (wires F c)]
  simp [Fintype.card_prod,Inc];ring

#print axioms wires
#print axioms core
#print axioms owner_aux
#print axioms measured
end Paper7.PermissionUniversalAuxPorts
