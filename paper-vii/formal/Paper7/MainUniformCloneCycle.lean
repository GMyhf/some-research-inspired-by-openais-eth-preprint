import Paper7.MainUniformScheduledLeaf

/-! One public cycle on each occurrence fibre, obtained by inserting
positions in the original input order. Each declared name owns its
representative, including names absent from every source clause. -/
namespace Paper7.MainUniform.CloneCycle
universe u
variable {A:Type u} [DecidableEq A] {I:ℕ}
abbrev Vertex (A:Type u) (I:ℕ):=Sum A (Fin I)
def exchange (v:Fin I→A) (i:Fin I):Equiv.Perm (Vertex A I):=Equiv.swap (.inl (v i)) (.inr i)
def stage (v:Fin I→A):ℕ→Equiv.Perm (Vertex A I)
  | 0=>Equiv.refl _
  | j+1=>if h:j<I then (stage v j).trans (exchange v ⟨j,h⟩) else stage v j
theorem untouched (v:Fin I→A) (i:Fin I) (j:ℕ) (le:j ≤ i.val):stage v j (.inr i)=.inr i:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    have lt_:j<I:=by have h:=i.isLt;omega
    rw [stage,dif_pos lt_,Equiv.trans_apply,ih (by omega)]
    apply Equiv.swap_apply_of_ne_of_ne (by simp)
    intro e;have n:=congrArg Fin.val (Sum.inr.inj e);change i.val=j at n;omega

theorem exchanged {B:Type} (v:Fin I→A) (x:Vertex A I→B) (i:Fin I) (same:x (.inr i)=x (.inl (v i))) (u:Vertex A I):
    x (exchange v i u)=x u:=by
  rw [exchange,Equiv.swap_apply_def]
  split_ifs with l r
  · rw [l];exact same
  · rw [r];exact same.symm
  · rfl

theorem invariants {B:Type} (v:Fin I→A) (x:Vertex A I→B) (j:ℕ) (cap:j≤I):
    (∀u,x (stage v j u)=x u) ↔ ∀i:Fin I,i.val<j→x (.inr i)=x (.inl (v i)):=by
  induction j with
  | zero=>simp [stage]
  | succ j ih=>
    have lt_:j<I:=by omega
    let i:Fin I:=⟨j,lt_⟩
    have next (u:Vertex A I):stage v (j+1) u=exchange v i (stage v j u):=by rw [stage,dif_pos lt_];rfl
    have old_:=untouched v i j le_rfl
    constructor
    · intro fixed
      have own:x (.inr i)=x (.inl (v i)):=by
        have z:=fixed (.inr i);rw [next,old_,exchange,Equiv.swap_apply_right] at z;exact z.symm
      have prev (u:Vertex A I):x (stage v j u)=x u:=by simpa only [next,exchanged v x i own] using fixed u
      intro k small
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ small) with less|eq_
      · exact (ih lt_.le).mp prev k less
      · exact (Fin.ext eq_:k=i) ▸ own
    · intro same u
      have own:=same i (Nat.lt_succ_self _)
      rw [next,exchanged v x i own]
      exact (ih lt_.le).mpr (fun k h=>same k (Nat.lt_succ_of_lt h)) u

theorem equal_bits {X:Type*} [Fintype X] (π:Equiv.Perm X) (x:X→Bool):
    (∀u,x u=true→x (π u)=true) ↔ ∀u,x (π u)=x u:=by
  classical
  refine ⟨?_,fun h u yes=>by rw [h,yes]⟩
  intro closed
  let S:=Finset.univ.filter (fun i:X=>x i=true)
  have less:S.image π⊆S:=by
    intro u in_;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp in_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,closed v (Finset.mem_filter.mp hv).2⟩
  have equal:S.image π=S:=Finset.eq_of_subset_of_card_le less (by rw [Finset.card_image_of_injective _ π.injective])
  intro u
  have ent:(π u∈S)↔u∈S :=by
    conv_lhs=>rw [←equal]
    constructor
    · intro h;obtain ⟨v,hv,e⟩:=Finset.mem_image.mp h;exact π.injective e ▸ hv
    · intro h;exact Finset.mem_image.mpr ⟨u,h,rfl⟩
  have prop:(x (π u)=true)↔x u=true:=by simpa [S] using ent
  cases h:x u <;>cases h':x (π u) <;>simp_all
end Paper7.MainUniform.CloneCycle
#print axioms Paper7.MainUniform.CloneCycle.invariants
#print axioms Paper7.MainUniform.CloneCycle.equal_bits
