import Paper7.AlgebraPermissionDiagonalOrder

/-! A constructive pairing of every unused physical endpoint. Used
auxiliary varOrder pair their two clause-side ports; a possible
leftover auxiliary variable contributes two further pairs. -/
namespace Paper7.PermissionDiagonalPairing
open DefinitionalCNF CNFCloning PermissionUniversalAux PermissionDiagonalPorts
  PermissionDiagonalMatching PermissionDiagonalOrder
abbrev Extra (h k:ℕ):=Fin (2*copies h k-h*k)

def varOrder {E:Type} (e:E≃Fin h) (k:ℕ):(E×Fin k)⊕Extra h k≃Fin (copies h k)×Bool:=
  (Equiv.sumCongr ((Equiv.prodCongr e (.refl _)).trans finProdFinEquiv) (.refl _)).trans
    (finSumFinEquiv.trans ((finCongr (by have:=(capacity h k).1;omega)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (.refl _) finTwoEquiv))))

theorem used (e:E≃Fin h) (p:E×Fin k):varOrder e k (.inl p)=assign e k p:=by
  apply Prod.ext
  · rfl
  · change (finTwoEquiv _) = decide (_%2=1)
    apply Bool.eq_iff_iff.mpr
    simp [finTwoEquiv,Fin.modNat,Fin.ext_iff]

def sides {E:Type} (k:ℕ):E×Inc k≃E⊕((E×Fin k)×Bool) where
  toFun p:=match p with
    | (u,none)=>.inl u
    | (u,some (i,s))=>.inr ((u,i),s)
  invFun p:=match p with
    | .inl u=>(u,none)
    | .inr ((u,i),s)=>(u,some (i,s))
  left_inv p:=by rcases p with ⟨u,_|⟨i,s⟩⟩ <;> rfl
  right_inv p:=by rcases p with u|⟨⟨u,i⟩,s⟩ <;> rfl

abbrev Rest (E:Type) (h k:ℕ):=(E×Fin k)⊕(Extra h k×Bool)

def domain (E:Type) (h k:ℕ):((E×Fin (k+1))⊕Rest E h k)×Bool≃
    (E×(Target k×Bool))⊕((Extra h k×Bool)×Bool):=
  (Equiv.prodCongr ((Equiv.sumAssoc ..).symm.trans
    (Equiv.sumCongr (Equiv.prodSumDistrib ..).symm (.refl _))) (.refl _)).trans
      ((Equiv.sumProdDistrib ..).trans (Equiv.sumCongr (Equiv.prodAssoc ..) (.refl _)))

def mapped {E:Type} (e:E≃Fin h) (k:ℕ):(E×Inc k)⊕(Extra h k×Bool)≃E⊕(Fin (copies h k)×(Bool×Bool)):=
  (Equiv.sumCongr (sides k) (.refl _)).trans
    ((Equiv.sumAssoc ..).trans (Equiv.sumCongr (.refl _)
      ((Equiv.sumProdDistrib ..).symm.trans ((Equiv.prodCongr (varOrder e k) (.refl _)).trans (Equiv.prodAssoc ..)))))

theorem selected_site (e:E≃Fin h) (k:ℕ) (v:E×Inc k):mapped e k (.inl v)=named e k v:=by
  rcases v with ⟨u,_|⟨i,s⟩⟩
  · rfl
  · change Sum.inr ((varOrder e k (.inl (u,i))).1,(varOrder e k (.inl (u,i))).2,s)=_
    rw [used];rfl

def raw {E:Type} (e:E≃Fin h) (k:ℕ):((E×Fin (k+1))⊕Rest E h k)×Bool≃
    (E⊕(Fin (copies h k)×(Bool×Bool)))×Bool:=
  (domain E h k).trans ((Equiv.sumCongr
    ((Equiv.prodCongr (.refl _) (matchPort k)).trans (Equiv.prodAssoc ..).symm) (.refl _)).trans
      ((Equiv.sumProdDistrib ..).symm.trans (Equiv.prodCongr (mapped e k) (.refl _))))

variable {V:Type} (F:CNF V) (k:ℕ)
local notation "e" => numbering F
local notation "g" => copies (total F) k

def all_:((Segments F k)⊕Rest (Position F) (total F) k)×Bool≃Position (PermissionDiagonalCNF.actual F g)×Bool:=
  (raw e k).trans (Equiv.prodCongr (port F g) (.refl _))

theorem segment (u:Position F) (j:Fin (k+1)) (s:Bool):all_ F k (.inl (u,j),s)=real F e k (u,j,s):=by
  let x:=matchPort k (.inl j,s)
  change ((port F g) (mapped e k (.inl (u,x.1))),x.2)=((port F g) (named e k (u,x.1)),x.2)
  rw [selected_site]

theorem unused (z:Rest (Position F) (total F) k) (s:Bool):(all_ F k (.inr z,s))∉Set.range (real F e k):=by
  rintro ⟨⟨u,j,t⟩,eq⟩
  rw [←segment] at eq
  have bad:=(all_ F k).injective eq
  cases bad

#print axioms all_
#print axioms segment
#print axioms unused
end Paper7.PermissionDiagonalPairing
