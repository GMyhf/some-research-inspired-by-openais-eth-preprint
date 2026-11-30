import Paper7.FourCloneMomentCNF

/-! The four actual negative-literal implication wires form a
sign-independent matching per source vertex. This gives a public
nonpin population whose original two endpoints never repeat. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open MainClonedCNF NativeNetwork
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)

def selected (u:V×Fin 4):Wire G:=(cycle_ G u.1 u.2 false,true)
def pinWire (v:V):Wire G:=(pin G v,true)
def paired (v:V):Wire G:=(pin G v,false)

omit [Fintype V] in
theorem matching:
    Function.Injective (fun u=>(selected G u).1) ∧ Function.Injective (fun u=>owner G regular (selected G u)):=by
  constructor
  · intro u v eq_
    have raw:(u.1,u.2,false)=(v.1,v.2,false):=Sum.inr.inj (Sum.inr.inj eq_)
    exact Prod.ext (congrArg (fun z:V×Fin 4×Bool=>z.1) raw) (congrArg (fun z:V×Fin 4×Bool=>z.2.1) raw)
  · intro u v eq_;exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj eq_))

omit [Fintype V] in
theorem pin_ends (v:V):
    owner G regular (pinWire G v)=Sum.inr (Sum.inl v) ∧ owner G regular (paired G v)=Sum.inl (v,0) ∧
      (pinWire G v).1=(paired G v).1:=⟨rfl,rfl,rfl⟩
omit [Fintype V] in
theorem no_pin (u:V×Fin 4) (v:V):
    (selected G u).1≠(pinWire G v).1 ∧ owner G regular (selected G u)≠owner G regular (pinWire G v) ∧
    owner G regular (selected G u)≠owner G regular (paired G v):=by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h
omit [DecidableEq V] in
theorem matching_size:Fintype.card (V×Fin 4)=4*Fintype.card V:=by rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]

def passes (σ:V→Bool) (x:Wire G→Bool):Prop:=(∀p,rowAccept G p x=true) ∧ ∀u,colAccept G regular σ u x=true
def pinned (σ:V→Bool):Wire G→Bool:=assignment G regular (fun u=>σ u.1)

theorem supported (σ:V→Bool) (x:Wire G→Bool):passes G regular σ x ↔ x=pinned G regular σ ∧ PinnedCNF.AllEdges G σ:=by
  constructor
  · rintro ⟨rows,cols⟩
    have eq:=propagated G regular x rows (fun u=>cols (.inl u))
    have all_:(∀u,colAccept G regular σ u (assignment G regular (read G x))=true):=fun u=>eq ▸ cols u
    obtain ⟨same,edges⟩:=(accepted G regular σ (read G x)).mp all_
    exact ⟨eq.symm.trans (congrArg (assignment G regular) same),edges⟩
  · rintro ⟨rfl,edges⟩
    exact ⟨fun _=>decide_eq_true rfl,(accepted G regular σ (fun u=>σ u.1)).mpr ⟨rfl,edges⟩⟩

theorem product_bits {I:Type} [Fintype I] (f:I→Bool) :
    (∏i,numeral (R:=ℤ) (f i))=if ∀i,f i=true then 1 else 0:=by
  classical by_cases all_:∀i,f i=true
  · simp [numeral,all_]
  · push_neg at all_
    obtain ⟨i,wrong⟩:=all_
    have no:¬∀j,f j=true:=fun h=>wrong (h i)
    rw [if_neg no,Finset.prod_eq_zero (Finset.mem_univ i)];simp [numeral,wrong]

theorem contraction_exact (σ:V→Bool):
    contraction (network G regular ℤ σ)=((PinnedCNF.modelCount (MainClonedCNF.formula G (leftSlot G regular) (rightSlot G regular) σ)):ℤ):=by
  classical
  rw [MainClonedCNF.modelCount_cloned,PinnedCNF.count_eq_indicator]
  unfold contraction
  change (∑x:Wire G→Bool,(∏p,numeral (R:=ℤ) (rowAccept G p x))*∏u,numeral (colAccept G regular σ u x))=_
  have point (x:Wire G→Bool):
      (∏p,numeral (R:=ℤ) (rowAccept G p x))*(∏u,numeral (colAccept G regular σ u x))=
      if x=pinned G regular σ ∧ PinnedCNF.AllEdges G σ then 1 else 0:=by
    rw [product_bits,product_bits]
    have same:=supported G regular σ x
    let a:=∀p,rowAccept G p x=true
    let b:=∀u,colAccept G regular σ u x=true
    change (a ∧ b) ↔ _ at same
    change (if a then 1 else 0:ℤ)*(if b then 1 else 0)=(if _ then 1 else 0)
    by_cases ha:a <;>by_cases hb:b <;>simp only [←same,ha,hb,and_self,and_false,false_and,if_true,if_false,zero_mul,mul_zero,one_mul]
  simp_rw [point]
  by_cases edges:PinnedCNF.AllEdges G σ <;>simp [edges]

end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.matching
#print axioms Paper7.FourCloneMoment.CNF.contraction_exact
