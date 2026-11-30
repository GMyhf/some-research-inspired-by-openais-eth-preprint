import Paper7.MainUniformCorrectionMasks

/-! Legally ranked records occur once each, so summing the actual stream
is precisely the original nested touched/deleted sum with its parity sign. -/
noncomputable section
namespace Paper7.MainUniform.Corrections.Table
open scoped BigOperators

abbrev Pairs (t:Table):=ΣE:{E:Finset (Fin t.n)//E.card≤t.q},{D:Finset (Fin t.n)//D⊆E.val}
def atRank (t:Table) (i:Fin t.C):Query:=⟨t.n,t.q,i.val,t.positive,i.isLt⟩
def pairAt (t:Table) (i:Fin t.C):Pairs t:=⟨⟨(atRank t i).E,(atRank t i).budget⟩,⟨(atRank t i).D,(atRank t i).included⟩⟩
def byPair (t:Table) (x:Pairs t):Fin t.C:=⟨rank t.q (fromSets x.1.val x.2.val),by
  obtain ⟨bound,_⟩:=inverse (fromSets x.1.val x.2.val) t.q (by rw [charged];exact x.1.property)
  simpa only [size_sets] using bound⟩
private theorem subEqual {A:Type} {P Q:A→Prop} (same:P=Q) (u:Subtype P) (v:Subtype Q) (eq_:u.val=v.val):HEq u v:=by
  subst Q;exact heq_of_eq (Subtype.ext eq_)
def order (t:Table):Fin t.C≃Pairs t where
  toFun:=t.pairAt
  invFun:=t.byPair
  left_inv i:=by
    apply Fin.ext
    change rank t.q (fromSets (t.atRank i).E (t.atRank i).D)=i.val
    rw [Query.E,Query.D,Query.letters,reconstruct _ (length_word ..)]
    exact rank_word t.n t.q i.val i.isLt
  right_inv x:=by
    obtain ⟨E,D⟩:=x
    have rec_:=inverse (fromSets E.val D.val) t.q (by rw [charged];exact E.property)
    rw [size_sets] at rec_
    have getE:(t.pairAt (t.byPair ⟨E,D⟩)).1=E:=by
      apply Subtype.ext;change touched (word t.n t.q (rank t.q (fromSets E.val D.val)))=E.val
      rw [rec_.2];exact (recover _ _ D.property).1
    apply Sigma.ext getE
    apply subEqual (congrArg (fun E:{E:Finset (Fin t.n)//E.card≤t.q}=>fun D:Finset (Fin t.n)=>D⊆E.val) getE)
    change deleted (word t.n t.q (rank t.q (fromSets E.val D.val)))=D.val
    rw [rec_.2];exact (recover _ _ D.property).2

theorem sum {A:Type} [AddCommMonoid A] (p:Table) (f:Finset (Fin p.n)→Finset (Fin p.n)→A):
    (∑i:Fin p.C,f (p.atRank i).E (p.atRank i).D)=
      ∑E∈Finset.univ.filter (fun E:Finset (Fin p.n)=>E.card≤p.q),∑D∈E.powerset,f E D:=by
  let g:=fun x:Pairs p=>f x.1.val x.2.val
  change (∑i,g (p.order i))=_
  rw [p.order.sum_comp g,Fintype.sum_sigma]
  let h:=fun E:Finset (Fin p.n)=>∑D∈E.powerset,f E D
  rw [Finset.sum_subtype (p:=fun E:Finset (Fin p.n)=>E.card≤p.q) _ (by simp) h]
  apply Finset.sum_congr rfl;intro E _
  exact (Finset.sum_subtype E.val.powerset (fun D=>Finset.mem_powerset) (f E.val)).symm

theorem signed {S:Type} [CommRing S] (p:Query):((if p.negative then -1 else 1):S)=(-1:S)^p.D.card:=by
  rw [neg_one_pow_eq_pow_mod_two];have h:=Nat.mod_lt p.D.card (by decide:0<2)
  rcases (show p.D.card%2=0 ∨ p.D.card%2=1 by omega) with s|s <;>simp [Query.negative,s]
end Paper7.MainUniform.Corrections.Table
#print axioms Paper7.MainUniform.Corrections.Table.sum
#print axioms Paper7.MainUniform.Corrections.Table.signed
