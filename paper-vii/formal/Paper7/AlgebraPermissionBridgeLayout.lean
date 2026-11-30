import Paper7.AlgebraPermissionBridgeEvaluator

/-! A labelled path of small blocks or complete endpoint blocks remains
recognizable when an arbitrary bridge splits a block. The conditions below
are pointwise graph and cardinality conditions; no local answers are supplied. -/
namespace Paper7.PermissionBridgeLayout
open Finset PermissionBridgeReach PermissionBridgeSplit PermissionBridgeFind PermissionBridgeLocal PermissionBridgeLeaf

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V) (level:V→ℕ)

def Small (j:ℕ):Prop:=(univ.filter (fun x=>level x=j)).card≤6

structure Layer (G:Graph V) (level:V→ℕ) (j:ℕ) where
  first:V→Bool
  last:V→Bool
  noIncoming:∀x y,level x=j→level y=j→first y=true→G x y=false
  noOutgoing:∀x y,level x=j→level y=j→last x=true→G x y=false
  internal:∀x y,level x=j→level y=j→x≠y→last x=false→first y=false→(first x=false ∨ last y=false)→G x y=true

structure Shape : Prop where
  thin:∀t x y z w,level x≤t→t<level y→level z≤t→t<level w→shadow G x y=true→shadow G z w=true→x=z ∧ y=w
  blocks:∀j,Small level j ∨ Nonempty (Layer G level j)

variable (law:Shape G level)

include law in
omit [LinearOrder V] in
theorem inherit {W:Type} [Fintype W] [LinearOrder W] (e:W↪V):Shape (fun x y=>G (e x) (e y)) (level ∘ e):=by
  refine ⟨fun t x y z w h1 h2 h3 h4 h5 h6=>?_,?_⟩
  · obtain ⟨xx,yy⟩:=law.thin t (e x) (e y) (e z) (e w) h1 h2 h3 h4 h5 h6
    exact ⟨e.injective xx,e.injective yy⟩
  · intro j
    rcases law.blocks j with size|existsPart
    · left
      refine (card_le_card_of_injOn e (fun x hx=>?_) e.injective.injOn).trans size
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · obtain ⟨part⟩:=existsPart
      right;exact ⟨⟨part.first ∘ e,part.last ∘ e,fun x y=>part.noIncoming (e x) (e y),fun x y=>part.noOutgoing (e x) (e y),
         fun x y h1 h2 ne=>part.internal (e x) (e y) h1 h2 (e.injective.ne ne)⟩⟩

include law in
theorem one_block (a d:V) (j:ℕ) (const_:∀x,level x=j):leaf G a d≠none:=by
  intro unknown_
  have whole:=PermissionBridgeLeaf.unknown G a d unknown_
  have conditions:=(of_decide_eq_true whole.1)
  have big:=PermissionBridgeEvaluator.large G a d unknown_
  rcases law.blocks j with small|existsPart
  · have eq:(univ.filter (fun x=>level x=j))=univ:=eq_univ_of_forall (fun x=>mem_filter.mpr ⟨mem_univ x,const_ x⟩)
    unfold Small at small;rw [eq,card_univ] at small;omega
  · obtain ⟨P⟩:=existsPart
    have in_(x:V)(h:x≠a):P.first x=false:=by
      apply Bool.eq_false_iff.mpr;intro first
      obtain ⟨y,arc⟩:=conditions.2.1 x h
      exact Bool.noConfusion (arc.symm.trans (P.noIncoming y x (const_ y) (const_ x) first))
    have out(x:V)(h:x≠d):P.last x=false:=by
      apply Bool.eq_false_iff.mpr;intro last
      obtain ⟨y,arc⟩:=conditions.2.2 x h
      exact Bool.noConfusion (arc.symm.trans (P.noOutgoing x y (const_ x) (const_ y) last))
    have full:complete G a d=true:=by
      simp only [complete,decide_eq_true_eq];intro x y hx hy ne one
      exact P.internal x y (const_ x) (const_ y) ne (out x hx) (in_ y hy) (one.imp (in_ x) (out y))
    have raw:=whole.2;unfold localCount at raw
    by_cases eq:a=d <;> simp [eq,Nat.not_le.mpr big,full] at raw

#print axioms inherit
#print axioms one_block
end Paper7.PermissionBridgeLayout
