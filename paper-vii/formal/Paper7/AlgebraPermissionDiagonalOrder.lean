import Paper7.AlgebraPermissionDiagonalMatching

/-! Number literal occurrences by the order in the original flat
clause file. The pure-diagonal port matching uses this concrete
enumeration of old edges, including through empty clauses. -/
namespace Paper7.PermissionDiagonalOrder
open DefinitionalCNF CNFCloning PermissionDiagonalMatching

def total {V:Type} (F:CNF V):ℕ:=(F.map List.length).sum
def first {V:Type} (D:Clause V) (F:CNF V):Position (D::F)≃Fin D.length⊕Position F where
  toFun p:=Fin.cases (motive:=fun j=>Fin ((D::F)[j].length)→_)
    (fun t=>Sum.inl t) (fun i t=>Sum.inr ⟨i,t⟩) p.1 p.2
  invFun q:=match q with
    | .inl t=>⟨⟨0,by simp⟩,t⟩
    | .inr ⟨i,t⟩=>⟨i.succ,t⟩
  left_inv p:=by rcases p with ⟨i,t⟩;induction i using Fin.cases with
                 | zero=>rfl
                 | succ i=>rfl
  right_inv p:=by rcases p with t|⟨i,t⟩ <;> rfl

def numbering {V:Type} :(F:CNF V)→Position F≃Fin (total F)
  | []=>⟨fun p=>Fin.elim0 p.1,Fin.elim0,fun p=>Fin.elim0 p.1,fun i=>Fin.elim0 i⟩
  | D::F=>(first D F).trans ((Equiv.sumCongr (.refl _) (numbering F)).trans finSumFinEquiv)

theorem measured {V:Type} (F:CNF V):Fintype.card (Position F)=total F:=
  (Fintype.card_congr (numbering F)).trans (Fintype.card_fin _)

variable {V:Type} (F:CNF V) (k:ℕ)
local notation "e" => numbering F
local notation "c" => PermissionDiagonalPorts.copies (total F) k
local notation "G" => PermissionDiagonalCNF.actual F c
abbrev Segments:=Position F×Fin (k+1)
abbrev Spare:=Fin (Fintype.card (Position G)-total F*(k+1))

noncomputable def alignment:((Segments F k)⊕(Spare F k))×Bool≃Position G×Bool:=
  (Equiv.sumProdDistrib ..).trans ((Equiv.sumCongr
    ((Equiv.prodAssoc ..).trans (Equiv.ofInjective _ (real F e k).injective))
    (paired F e k)).trans (Equiv.sumCompl (·∈Set.range (real F e k))))

theorem selected (u:Position F) (j:Fin (k+1)) (s:Bool):
    alignment F k (.inl (u,j),s)=real F e k (u,j,s):=rfl
theorem unused (i:Spare F k) (s:Bool):
    alignment F k (.inr i,s)=(paired F e k (i,s)).val:=rfl

#print axioms numbering
#print axioms selected
#print axioms unused
end Paper7.PermissionDiagonalOrder
