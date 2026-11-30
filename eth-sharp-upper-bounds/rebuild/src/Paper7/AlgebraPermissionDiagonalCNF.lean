import Paper7.AlgebraPermissionUniversalAuxPorts
import Mathlib.Logic.Equiv.Fin.Basic

/-! The ordinary auxiliary file for pure-diagonal U5. It uses one
global bank of three-clause components, retains the input-clause order,
and prints each new pair in increasing index order. -/
namespace Paper7.PermissionDiagonalCNF
open DefinitionalCNF CNFCloning PermissionUniversalAux
open PermissionUniversalAuxCNF (copyClause copy_eval)
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) (g:ℕ)
abbrev Var:=V⊕(Fin g×Bool)
abbrev Row:=Fin F.length⊕(Fin g×Fin 3)

def order:Row F g≃Fin (F.length+g*3):=(Equiv.sumCongr (.refl _) finProdFinEquiv).trans finSumFinEquiv
def aux (i:Fin g) (b:Bool):Var (V:=V) g:=.inr (i,b)
def clause:Row F g→Clause (Var (V:=V) g)
  | .inl i=>copyClause Sum.inl F[i]
  | .inr (i,j)=>copyClause (aux g i) gadget[j]
def actual:CNF (Var (V:=V) g):=List.ofFn fun i=>clause F g ((order F g).symm i)
def row:Row F g≃Fin (actual F g).length:=(order F g).trans (finCongr (by simp [actual]))

theorem at_row (i:Row F g):(actual F g)[row F g i]=clause F g i:=by simp [actual,row]

def occ:((i:Row F g)×Fin (clause F g i).length)≃Position (actual F g):=
  (Equiv.sigmaCongrRight (fun i=>finCongr (congrArg List.length (at_row F g i).symm))).trans
  (Equiv.sigmaCongrLeft (β:=fun i:Fin (actual F g).length=>Fin (actual F g)[i].length) (row F g))

theorem at_port (q:(i:Row F g)×Fin (clause F g i).length):
    (actual F g)[(occ F g q).1][(occ F g q).2]=(clause F g q.1)[q.2]:=by
  rcases q with ⟨i,j⟩
  change (actual F g)[row F g i][j.val]'_=(clause F g i)[j.val]
  simp only [at_row]

theorem holds (x:Var (V:=V) g→Bool):Holds (actual F g) x ↔ ∀i:Row F g,clauseValue x (clause F g i)=true:=by
  simp only [Holds,actual,List.mem_ofFn]
  constructor
  · intro s i;apply s;exact ⟨order F g i,by rw [Equiv.symm_apply_apply]⟩
  · rintro s _ ⟨i,rfl⟩;exact s _

theorem models (x:Var (V:=V) g→Bool):Holds (actual F g) x ↔ Holds F (x∘Sum.inl) ∧ ∀i b,x (.inr (i,b))=false:=by
  rw [holds]
  constructor
  · intro all_
    refine ⟨?_,?_⟩
    · intro D mem;obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem mem
      exact (copy_eval Sum.inl F[i] x) ▸ all_ (.inl ⟨i,hi⟩)
    · intro i
      have local_:Holds gadget (x∘aux g i):=by
        intro D mem;obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem mem
        exact (copy_eval (aux g i) gadget[j] x) ▸ all_ (.inr (i,⟨j,hj⟩))
      have local_':=(unique _).mp local_
      intro b;cases b;exact local_'.1;exact local_'.2
  · rintro ⟨hard,zero_⟩ (i|⟨i,j⟩)
    · rw [clause,copy_eval];exact hard _ (List.getElem_mem ..)
    · rw [clause,copy_eval];exact (unique _).mpr ⟨zero_ i false,zero_ i true⟩ _ (List.getElem_mem ..)

def solution:{x:Var (V:=V) g→Bool // Holds (actual F g) x}≃{z:V→Bool // Holds F z} where
  toFun x:=⟨x.val∘Sum.inl,((models F g x.val).mp x.property).1⟩
  invFun z:=⟨Sum.elim z.val (fun _=>false),(models F g _).mpr ⟨z.property,fun _ _=>rfl⟩⟩
  left_inv x:=by apply Subtype.ext;funext j;rcases j with j|⟨i,b⟩;rfl;exact (((models F g _).mp x.property).2 i b).symm
  right_inv _:=rfl

theorem sizes [Fintype V]:Fintype.card (Var (V:=V) g)=Fintype.card V+2*g ∧ (actual F g).length=F.length+3*g:=by
  simp [Var,Fintype.card_prod,actual,Nat.mul_comm]

#print axioms at_port
#print axioms solution
#print axioms sizes
end Paper7.PermissionDiagonalCNF
