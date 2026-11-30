import Paper7.FourCloneMomentPortBudget

/-! Count all original column bits and shifted ports across the
entire product. Every physical wire belongs to exactly one group,
and every last-seat column has a distinct packet number. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativePackets
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  {R:Type} [CommRing R] (σ:V→Bool) {a B d r:ℕ}
  (F:Packing (network G reg R σ) a B) (O:Ownership F d r)
abbrev World:=(g:Fin r)×Ports G reg σ F O g
def globalWire:World G reg σ F O↪Wire G where
  toFun u:=u.2.2.val
  inj':=by
    rintro ⟨g,⟨⟨v,hv⟩,⟨e,he⟩⟩⟩ ⟨h,⟨⟨w,hw⟩,⟨f,hf⟩⟩⟩ same
    change e=f at same;subst f;cases he;cases hf;cases hv;cases hw;rfl
theorem counts:
    (∑g,Fintype.card (Ports G reg σ F O g))≤Fintype.card (Wire G) ∧
    (∑g,(activePorts G reg σ F O g).card)≤B:=by
  have first:=Fintype.card_le_of_injective _ (globalWire G reg σ F O).injective
  let Q:=(g:Fin r)×(activePorts G reg σ F O g)
  let loc:Q→World G reg σ F O:=fun q=>⟨q.1,q.2.val⟩
  have locinj:Function.Injective loc:=by
    rintro ⟨g,i⟩ ⟨h,j⟩ eq_
    have same:g=h:=congrArg Sigma.fst eq_;subst h
    exact congrArg (Sigma.mk g) (Subtype.ext (eq_of_heq (Sigma.mk.inj eq_).2))
  let wire:=globalWire G reg σ F O
  let seat:Q→Fin B:=fun q=>(F.colWire.symm (wire (loc q))).1
  have last_ (q:Q):Routing.last_ F (wire (loc q)):=selected_last G reg σ F O q.1 q.2.val.1 q.2.val.2 (Finset.mem_filter.mp q.2.property).2
  have second:=Fintype.card_le_of_injective seat (fun i j eq_=>locinj (wire.injective (at_most_one G reg σ F (last_ i) (last_ j) eq_)))
  exact ⟨by simpa only [World,Fintype.card_sigma] using first,by simpa only [Q,Fintype.card_sigma,Fintype.card_coe,Fintype.card_fin] using second⟩
abbrev cap (a:ℕ):=1+(Kernel.binomial a).natAbs
theorem localBound (g:Fin r):
    baseNat G reg σ F O g≤2^(Fintype.card (Ports G reg σ F O g))*(cap a)^(activePorts G reg σ F O g).card:=by
  let A:=activePorts G reg σ F O g
  let f:=fun q:Ports G reg σ F O g=>if q∈A then cap a else 1
  have prod_:(∏q,f q)=(cap a)^A.card:=by simp [f]
  have bound (x:(v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool):
      (∏v,natWeight G reg σ F O g v (x v))≤(cap a)^A.card:=by
    rw [←prod_,Fintype.prod_sigma]
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _);intro v _
    unfold natWeight
    have zero:(colAccept G reg σ v.val (OldColumns.extend (N:=network G reg R σ) v.val (x v))).toNat≤1:=by cases colAccept G reg σ v.val _ <;>decide
    apply (Nat.mul_le_mul_right _ zero).trans;rw [one_mul]
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _);intro e _
    by_cases hit:selectedCol G reg σ F O g v e
    · have mem:(⟨v,e⟩:Ports G reg σ F O g)∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
      simp only [f,mem,if_true,hit,true_and];split <;>simp [cap]
    · have miss:(⟨v,e⟩:Ports G reg σ F O g)∉A:=fun h=>hit (Finset.mem_filter.mp h).2
      simp [f,hit,miss]
  have many:=Fintype.card_congr (bitCoordinates G reg σ F O g)
  rw [baseNat,←Columns.baseline]
  calc
    _≤∑_x:(v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool,(cap a)^A.card:=Finset.sum_le_sum (fun x _=>bound x)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,many,Fintype.card_fun,Fintype.card_bool];rfl
theorem combined:(∏g,baseNat G reg σ F O g)≤2^Fintype.card (Wire G)*(cap a)^B:=by
  have sum_:=counts G reg σ F O;apply le_trans (Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun g _=>localBound G reg σ F O g))
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) sum_.1) (Nat.pow_le_pow_right (by simp [cap]) sum_.2)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.combined
