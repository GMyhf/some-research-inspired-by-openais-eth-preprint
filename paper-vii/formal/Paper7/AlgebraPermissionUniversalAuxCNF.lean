import Paper7.AlgebraPermissionUniversalIndexedCNF
import Paper7.AlgebraPermissionUniversalOddBundle

/-! The augmented formula as an actual list of signed literals.
Original variables and pairs assigned to different paths are disjoint.
Every auxiliary pair has its unique all-false Boolean extension. -/
namespace Paper7.PermissionUniversalAuxCNF
open DefinitionalCNF CNFCloning PermissionUniversalAux PermissionUniversalChain PermissionUniversalIndexedCNF
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) (c:ℕ)
abbrev Copy:=Position F×Fin c
abbrev Var:=V⊕(Copy F c×Bool)
abbrev Row:=Fin F.length ⊕ (Copy F c×Fin 3)

def copyClause {X Y:Type} (f:X→Y) (D:Clause X):Clause Y:=D.map (fun t=>(f t.1,t.2))
theorem copy_eval {X Y:Type} (f:X→Y) (D:Clause X) (x:Y→Bool):clauseValue x (copyClause f D)=clauseValue (x∘f) D:=by
  simp [clauseValue,literalValue,copyClause,List.any_map,Function.comp_def];rfl

def positive (p:Copy F c) (b:Bool):Var F c:=.inr (p,b)
def cl:Row F c→Clause (Var F c)
  | .inl i=>copyClause Sum.inl F[i]
  | .inr (p,j)=>copyClause (positive F c p) gadget[j]

noncomputable def actual:CNF (Var F c):=file (cl F c)

theorem at_input (x:Var F c→Bool):
    Holds (actual F c) x ↔ Holds F (x∘Sum.inl) ∧ ∀p:Copy F c,∀b:Bool,x (.inr (p,b))=false:=by
  rw [actual,holds]
  constructor
  · intro h
    have original:Holds F (x∘Sum.inl):=by
      intro D mem;obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem mem
      exact (copy_eval Sum.inl F[i] x) ▸ h (.inl ⟨i,hi⟩)
    refine ⟨original,?_⟩;intro p
    have local_:Holds gadget (x∘positive F c p):=by
      intro D mem;obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem mem
      exact (copy_eval (positive F c p) gadget[i] x) ▸ h (.inr (p,⟨i,hi⟩))
    have forced:=(PermissionUniversalAux.unique _).mp local_
    intro b;cases b;exact forced.1;exact forced.2
  · rintro ⟨h,zero⟩ (i|⟨p,j⟩)
    · rw [cl,copy_eval];exact h _ (List.getElem_mem ..)
    · have both:Holds gadget (x∘positive F c p):=(PermissionUniversalAux.unique _).mpr ⟨zero p false,zero p true⟩
      rw [cl,copy_eval];exact both _ (List.getElem_mem ..)

def extend (z:V→Bool):Var F c→Bool:=Sum.elim z (fun _=>false)
noncomputable def solution:{x:Var F c→Bool // Holds (actual F c) x}≃{x:V→Bool // Holds F x} where
  toFun x:=⟨x.val∘Sum.inl,((at_input F c x.val).mp x.property).1⟩
  invFun x:=⟨extend F c x.val,(at_input F c _).mpr ⟨x.property,fun _ _=>rfl⟩⟩
  left_inv x:=by
    apply Subtype.ext;funext j;rcases j with j|⟨p,b⟩;rfl
    exact (((at_input F c x.val).mp x.property).2 p b).symm
  right_inv _:=rfl

theorem three (width:∀D∈F,D.length≤3):∀D∈actual F c,D.length≤3:=by
  intro D mem;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
  generalize id_:(Fintype.equivFin (Row F c)).symm i=row
  rcases row with j|⟨p,j⟩
  · simpa [cl,copyClause] using width F[j] (List.getElem_mem ..)
  · fin_cases j <;> simp [cl,copyClause,gadget]

theorem size [Fintype V]:(actual F c).length=F.length+3*(Fintype.card (Position F)*c) ∧
    Fintype.card (Var F c)=Fintype.card V+2*(Fintype.card (Position F)*c):=by
  simp [actual,file,Row,Var,Copy,Fintype.card_prod];constructor <;> ring

#print axioms at_input
#print axioms solution
#print axioms size
end Paper7.PermissionUniversalAuxCNF
