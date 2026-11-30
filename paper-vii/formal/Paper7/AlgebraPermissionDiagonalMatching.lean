import Paper7.AlgebraPermissionDiagonalPorts

/-! Pair all internal path vertices across all input edges globally.
Every selected port is an actual incidence of the old hard input or
the proper side of an enumerated auxiliary two-occurrence variable. -/
namespace Paper7.PermissionDiagonalMatching
open DefinitionalCNF CNFCloning PermissionUniversalAux PermissionDiagonalPorts

def bucket {h k:ℕ} (a:Fin (h*k)):Fin (copies h k)×Bool:=
  (⟨a.val/2,by have:=a.isLt;unfold copies;omega⟩,decide (a.val%2=1))

theorem bucket_index {h k:ℕ} (a:Fin (h*k)):2*(bucket a).1.val+(bucket a).2.toNat=a.val:=by
  unfold bucket;by_cases eq:a.val%2=1 <;> simp [eq] <;> omega

def assign {E:Type} (e:E≃Fin h) (k:ℕ):E×Fin k↪Fin (copies h k)×Bool where
  toFun p:=bucket (finProdFinEquiv (e p.1,p.2))
  inj' x y eq:=by
    have v:=congrArg (fun q:Fin (copies h k)×Bool=>2*q.1.val+q.2.toNat) eq
    dsimp only at v
    rw [bucket_index,bucket_index] at v
    have w:=finProdFinEquiv.injective (Fin.ext v)
    exact Prod.ext (e.injective (congrArg Prod.fst w)) (congrArg (fun p:Fin h×Fin k=>p.2) w)

def named {E:Type} (e:E≃Fin h) (k:ℕ):E×Inc k→E⊕(Fin (copies h k)×(Bool×Bool))
  | (j,none)=>.inl j
  | (j,some (i,t))=>let q:=assign e k (j,i);.inr (q.1,q.2,t)

theorem named_injective {E:Type} (e:E≃Fin h) (k:ℕ):Function.Injective (named e k):=by
  rintro ⟨j,(_|⟨i,t⟩)⟩ ⟨l,(_|⟨m,s⟩)⟩ eq
  · simpa [named] using eq
  · cases eq
  · cases eq
  · have h':(assign e k (j,i)).1=(assign e k (l,m)).1 ∧
        (assign e k (j,i)).2=(assign e k (l,m)).2 ∧ t=s:=by simpa [named] using eq
    have pair:=(assign e k).injective (Prod.ext h'.1 h'.2.1)
    cases pair;rw [h'.2.2]

def selected {E:Type} (e:E≃Fin h) (k:ℕ):E×(Fin (k+1)×Bool)↪(E⊕(Fin (copies h k)×(Bool×Bool)))×Bool where
  toFun p:=let x:=matchPort k (.inl p.2.1,p.2.2);(named e k (p.1,x.1),x.2)
  inj' x y eq:=by
    obtain ⟨i,j,s⟩:=x;obtain ⟨l,m,t⟩:=y
    have named_:=named_injective e k (congrArg Prod.fst eq)
    have same:=congrArg Prod.snd eq
    have both:matchPort k (.inl j,s)=matchPort k (.inl m,t):=Prod.ext (congrArg Prod.snd named_) same
    have p:=(matchPort k).injective both
    have ij:i=l:=congrArg (fun z:E×Inc k=>z.1) named_
    have jm:j=m:=Sum.inl.inj (congrArg (fun z:Target k×Bool=>z.1) p)
    have st:s=t:=congrArg (fun z:Target k×Bool=>z.2) p
    exact Prod.ext ij (Prod.ext jm st)

variable {V:Type} (F:CNF V) (e:Position F≃Fin h) (k:ℕ)


def real:Position F×(Fin (k+1)×Bool)↪Position (PermissionDiagonalCNF.actual F (copies h k))×Bool:=
  (selected e k).trans ((Equiv.prodCongr (port F _) (Equiv.refl Bool)).toEmbedding)

theorem first (u:Position F):real F e k (u,0,false)=(port F _ (.inl u),false):=by
  simp [real,selected,matchPort,ends,named]
theorem last (u:Position F):real F e k (u,Fin.last k,true)=(port F _ (.inl u),true):=by
  simp [real,selected,matchPort,ends,named]

theorem joint_left (u:Position F) (i:Fin k):real F e k (u,i.castSucc,true)=
    (port F _ (.inr ((assign e k (u,i)).1,(assign e k (u,i)).2,false)),false):=by
  simp [real,selected,matchPort,ends,named]
theorem joint_right (u:Position F) (i:Fin k):real F e k (u,i.succ,false)=
    (port F _ (.inr ((assign e k (u,i)).1,(assign e k (u,i)).2,true)),false):=by
  simp [real,selected,matchPort,ends,named]

abbrev Unused:={q:Position (PermissionDiagonalCNF.actual F (copies h k))×Bool // q∉Set.range (real F e k)}
noncomputable instance unusedFin:Fintype (Unused F e k):=Fintype.ofFinite _

theorem leftover:Fintype.card (Unused F e k)=2*(Fintype.card (Position (PermissionDiagonalCNF.actual F (copies h k)))-h*(k+1)):=by
  classical
  let r:=real F e k
  have split_:=(Equiv.sumCongr (Equiv.ofInjective _ r.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (·∈Set.range r))
  have n:=Fintype.card_congr split_
  have he: Fintype.card (Position F)=h:=(Fintype.card_congr e).trans (Fintype.card_fin _)
  change Fintype.card ((Position F×(Fin (k+1)×Bool))⊕Unused F e k)=Fintype.card (Position (PermissionDiagonalCNF.actual F (copies h k))×Bool) at n
  rw [Fintype.card_sum] at n
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,he] at n
  let M:=Fintype.card (Position (PermissionDiagonalCNF.actual F (copies h k)))
  have ar:2*(h*(k+1))+Fintype.card (Unused F e k)=2*M:=by dsimp [M];nlinarith only [n]
  change Fintype.card (Unused F e k)=2*(M-h*(k+1))
  rw [Nat.mul_sub];omega

noncomputable def paired:Fin (Fintype.card (Position (PermissionDiagonalCNF.actual F (copies h k)))-h*(k+1))×Bool≃Unused F e k:=
  Fintype.equivOfCardEq (by rw [leftover,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm])

#print axioms real
#print axioms joint_left
#print axioms joint_right
#print axioms leftover
end Paper7.PermissionDiagonalMatching
