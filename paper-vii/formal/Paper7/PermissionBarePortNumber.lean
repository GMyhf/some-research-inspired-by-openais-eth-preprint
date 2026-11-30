import Paper7.PermissionBareSeedFields

/-! All original and filler endpoints have a common component number.
Each component has exactly two ordered sides. Reserved units are
numbered in source occurrence order; regular units in vacancy order. -/
namespace Paper7.PermissionBarePortNumber

inductive Tag where
  | old (side:Bool)
  | special (j:Fin 3) (side:Bool)
  | free (j:Fin 2) (side:Bool)
  deriving DecidableEq
def tags:List Tag:=[.old false,.old true,.special 0 false,.special 0 true,.special 1 false,.special 1 true,
  .special 2 false,.special 2 true,.free 0 false,.free 0 true,.free 1 false,.free 1 true]
theorem listed (t:Tag):t∈tags:=by cases t with
  | old b=>cases b <;>decide
  | special i b=>fin_cases i <;>cases b <;>decide
  | free i b=>fin_cases i <;>cases b <;>decide

abbrev Port (K F:ℕ):=(Fin K×Bool)⊕(((Fin K×Fin 3)⊕(Fin F×Fin 2))×Bool)
def total (K F:ℕ):=(K+(K*3+F*2))*2
def regroup (K F:ℕ):Port K F≃(Fin K⊕((Fin K×Fin 3)⊕(Fin F×Fin 2)))×Bool where
  toFun p:=match p with|.inl (i,s)=>(.inl i,s)|.inr (u,s)=>(.inr u,s)
  invFun p:=match p with|(.inl i,s)=>.inl (i,s)|(.inr u,s)=>.inr (u,s)
  left_inv p:=by rcases p with ⟨i,s⟩|⟨u,s⟩ <;>rfl
  right_inv p:=by rcases p with ⟨i|u,s⟩ <;>rfl

def enumerated (K F:ℕ):Port K F≃Fin (total K F):=(regroup K F).trans
  (((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
    finSumFinEquiv).prodCongr finTwoEquiv.symm |>.trans finProdFinEquiv)

def extent (K F:ℕ):Tag→ℕ
  | .old _|.special ..=>K
  | .free ..=>F
def at_ (K F:ℕ):(t:Tag)→Fin (extent K F t)→Port K F
  | .old b,i=>.inl (i,b)
  | .special j b,i=>.inr (.inl (i,j),b)
  | .free j b,i=>.inr (.inr (i,j),b)

def number (K i:ℕ):Tag→ℕ
  | .old b=>2*i+b.toNat
  | .special j b=>2*(K+(3*i+j.val))+b.toNat
  | .free j b=>2*(K+(3*K+(2*i+j.val)))+b.toNat

theorem printed (K F:ℕ) (t:Tag) (i:Fin (extent K F t)):
    (enumerated K F (at_ K F t i)).val=number K i.val t:=by
  cases t with
  | old b=>cases b <;>change _+2*i.val=2*i.val+_ <;>rw [Nat.add_comm] <;>rfl
  | special j b=>
    cases b
    · change 0+2*(K+(j.val+3*i.val))=2*(K+(3*i.val+j.val))+0;omega
    · change 1+2*(K+(j.val+3*i.val))=2*(K+(3*i.val+j.val))+1;omega
  | free j b=>
    cases b
    · change 0+2*(K+(K*3+(j.val+2*i.val)))=2*(K+(3*K+(2*i.val+j.val)))+0;omega
    · change 1+2*(K+(K*3+(j.val+2*i.val)))=2*(K+(3*K+(2*i.val+j.val)))+1;omega

theorem covers (u:Port K F):∃t,∃i:Fin (extent K F t),at_ K F t i=u:=by
  rcases u with ⟨i,b⟩|⟨⟨i,j⟩|⟨i,j⟩,b⟩
  · exact ⟨.old b,i,rfl⟩
  · exact ⟨.special j b,i,rfl⟩
  · exact ⟨.free j b,i,rfl⟩

end Paper7.PermissionBarePortNumber
#print axioms Paper7.PermissionBarePortNumber.printed
