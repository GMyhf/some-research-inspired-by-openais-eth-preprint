import Paper7.AlgebraPermissionDiagonalCNF
import Paper7.AlgebraPermissionDiagonalSchedule

/-! Give every real literal in the augmented file its exact position,
variable and sign; size the single shared auxiliary-variable bank. -/
namespace Paper7.PermissionDiagonalPorts
open DefinitionalCNF CNFCloning PermissionUniversalAux
open PermissionUniversalAuxPorts (place)
open PermissionUniversalAuxCNF (copyClause)
open PermissionDiagonalCNF
open scoped Classical
variable {V:Type} (F:CNF V) (g:ℕ)
abbrev Named:=Position F⊕(Fin g×(Bool×Bool))

def split:(Position F⊕(Fin g×Position gadget))≃((i:Row F g)×Fin (clause F g i).length) where
  toFun q:=match q with
    | .inl ⟨i,j⟩=>⟨.inl i,⟨j.val,by rw [clause,copyClause,List.length_map];exact j.isLt⟩⟩
    | .inr (p,⟨i,j⟩)=>⟨.inr (p,i),⟨j.val,by rw [clause,copyClause,List.length_map];exact j.isLt⟩⟩
  invFun q:=match q with
    | ⟨.inl i,j⟩=>.inl ⟨i,⟨j.val,by simpa [clause,copyClause] using j.isLt⟩⟩
    | ⟨.inr (p,i),j⟩=>.inr (p,⟨i,⟨j.val,by simpa [clause,copyClause] using j.isLt⟩⟩)
  left_inv q:=by rcases q with ⟨i,j⟩|⟨p,⟨i,j⟩⟩ <;> rfl
  right_inv q:=by rcases q with ⟨i|⟨p,i⟩,j⟩ <;> rfl

def port:Named F g≃Position (actual F g):=
  (Equiv.sumCongr (.refl _) (.prodCongr (.refl _) place)).trans ((split F g).trans (occ F g))

theorem original (e:Position F):
    (actual F g)[(port F g (.inl e)).1][(port F g (.inl e)).2]=(.inl (owner F e),F[e.1][e.2].2):=by
  change (actual F g)[(occ F g (split F g (.inl e))).1][(occ F g (split F g (.inl e))).2]=_
  rw [at_port];simp [split,clause,copyClause,owner]

theorem variable_ (i:Fin g) (s t:Bool):owner (actual F g) (port F g (.inr (i,s,t)))=.inr (i,s):=by
  change ((actual F g)[(occ F g (split F g (.inr (i,place (s,t))))).1][(occ F g (split F g (.inr (i,place (s,t))))).2]).1=_
  rw [at_port];cases s <;> cases t <;> rfl

theorem positions:Fintype.card (Position (actual F g))=Fintype.card (Position F)+4*g:=by
  rw [←Fintype.card_congr (port F g)];simp [Named,Fintype.card_prod];ring

def copies (h k:ℕ):ℕ:=(h*k+1)/2

theorem capacity (h k:ℕ):h*k≤2*copies h k ∧ 2*copies h k≤h*k+1:=by unfold copies;omega

theorem totals [Fintype V] (k:ℕ):
    let h:=Fintype.card (Position F)
    let c:=copies h k
    Fintype.card (Var (V:=V) c)+(actual F c).length=Fintype.card V+F.length+5*c ∧
      2*Fintype.card (Position (actual F c))=2*h+8*c ∧
      2*(h*(k+1))≤2*Fintype.card (Position (actual F c)):=by
  let h:=Fintype.card (Position F)
  let c:=copies h k
  have room:= (capacity h k).1
  simp only [(sizes F _).1,(sizes F _).2,positions]
  change _∧_∧2*(h*(k+1))≤2*(h+4*c)
  simp only [Nat.mul_add,Nat.mul_one];dsimp [h,c] at *;omega

#print axioms original
#print axioms variable_
#print axioms totals
end Paper7.PermissionDiagonalPorts
