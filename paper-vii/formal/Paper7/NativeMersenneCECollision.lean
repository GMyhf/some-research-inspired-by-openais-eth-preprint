import Paper7.NativeGraphChosenLayout

/-! On the matching, the four real conditional-expectation counters split
as two pairs of independent word counters. This computes the actual
score of every trial word used by the chronological graph printer. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativeGraphLabels NativePhysicalSlots.Packing MainConditional
open scoped BigOperators

def pairWeight {X:Type} [Fintype X] [DecidableEq X] (p r:Option X):ℕ:=
  match p,r with
  | some v,some w=>if v=w then Fintype.card X*Fintype.card X else 0
  | _,_=>Fintype.card X

theorem pair_count {X:Type} [Fintype X] [DecidableEq X] (p r:Option X):
    Fintype.card {u:X×X // p.getD u.1=r.getD u.2}=pairWeight p r:=by
  classical
  cases p with
  | none=>
    cases r with
    | none=>
      let e:{u:X×X//u.1=u.2}≃X:=
        {toFun:=fun u=>u.val.1,invFun:=fun x=>⟨(x,x),rfl⟩,
         left_inv:=fun u=>Subtype.ext (Prod.ext rfl u.property),
         right_inv:=fun _=>rfl}
      exact Fintype.card_congr e
    | some b=>
      let e:{u:X×X//u.1=b}≃X:=
        {toFun:=fun u=>u.val.2,invFun:=fun x=>⟨(b,x),rfl⟩,
         left_inv:=fun u=>Subtype.ext (Prod.ext u.property.symm rfl),
         right_inv:=fun _=>rfl}
      exact Fintype.card_congr e
  | some a=>
    cases r with
    | none=>
      let e:{u:X×X//a=u.2}≃X:=
        {toFun:=fun u=>u.val.1,invFun:=fun x=>⟨(x,a),rfl⟩,
         left_inv:=fun u=>Subtype.ext (Prod.ext rfl u.property),
         right_inv:=fun _=>rfl}
      exact Fintype.card_congr e
    | some b=>
      by_cases h:a=b
      · subst b;simp [pairWeight,Fintype.card_prod]
      · simp [pairWeight,h]

theorem pair_comm {X:Type} [Fintype X] [DecidableEq X] (p r:Option X):pairWeight p r=pairWeight r p:=by
  cases p <;> cases r <;> simp [pairWeight,eq_comm]

def splitFour {X:Type}:(Fin 4→X)≃(X×X)×(X×X) where
  toFun u:=((u 0,u 1),(u 2,u 3))
  invFun u:=![u.1.1,u.1.2,u.2.1,u.2.2]
  left_inv u:=by funext i;fin_cases i <;>rfl
  right_inv _:=rfl

abbrev Words (a:ℕ):=NativePhysicalSlots.Packing.Label a
abbrev Frame (a E:ℕ):=State (Fin E⊕Fin E) (Words a)

def term (p:Frame a E) (i j:Fin E):ℕ:=
  if i=j then (W a)^4 else pairWeight (p (.inl i)) (p (.inl j))*pairWeight (p (.inr i)) (p (.inr j))

theorem cell (p:Frame a E) (i j:Fin E):hits id id i j p=term p i j:=by
  classical
  by_cases h:i=j
  · subst j;simp [hits,sample,term,Label,W]
  · let l:=fun u:Words a×Words a=>(p (.inl i)).getD u.1=(p (.inl j)).getD u.2
    let r:=fun u:Words a×Words a=>(p (.inr i)).getD u.1=(p (.inr j)).getD u.2
    let e:{u:Fin 4→Words a//sample id id i j p u}≃{u//l u}×{v//r v}:=
      {toFun:=fun u=>(⟨(u.val 0,u.val 1),(u.property.1.resolve_left h)⟩,
                       ⟨(u.val 2,u.val 3),(u.property.2.resolve_left h)⟩),
       invFun:=fun z=>⟨splitFour.symm (z.1.val,z.2.val),Or.inr z.1.property,Or.inr z.2.property⟩,
       left_inv:=fun u=>Subtype.ext (splitFour.symm_apply_apply u.val),
       right_inv:=fun _=>rfl}
    rw [term,if_neg h,←pair_count,←pair_count]
    exact (Fintype.card_congr e).trans (Fintype.card_prod _ _)

theorem term_comm (p:Frame a E) (i j:Fin E):term p i j=term p j i:=by
  by_cases h:i=j
  · subst j;rfl
  · simp only [term,if_neg h,if_neg (Ne.symm h),pair_comm (p (.inl i)) (p (.inl j)),pair_comm (p (.inr i)) (p (.inr j))]

theorem total (p:Frame a E):score id id p=∑i,∑j,term p i j:=by
  rw [as_sum,Fintype.sum_prod_type];simp only [cell]

theorem focused {X:Type} [Fintype X] [DecidableEq X] (j:X) (f:X→X→ℕ) (sym:∀x y,f x y=f y x):
    (∑x,∑y,f x y)=f j j+(∑x∈Finset.univ.erase j,∑y∈Finset.univ.erase j,f x y)+
      2*(∑x∈Finset.univ.erase j,f j x):=by
  classical
  let U:Finset X:=Finset.univ.erase j
  have split (g:X→ℕ):(∑x,g x)=(∑x∈U,g x)+g j:=(Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  rw [split (fun x=>∑y,f x y)]
  simp only [split (f _),Finset.sum_add_distrib]
  have col:(∑x∈U,f x j)=∑x∈U,f j x:=Finset.sum_congr rfl (fun x _=>sym x j)
  rw [col];dsimp only [U];omega

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.cell
#print axioms Paper7.NativeMersenne.GraphFirst.focused
