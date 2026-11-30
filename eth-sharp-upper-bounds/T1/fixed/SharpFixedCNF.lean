import SharpFixedGadgets
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Card

namespace SharpETH.Fixed
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Clause (V : Type*) := Finset (V × Bool)
abbrev Formula (V : Type*) := Finset (Clause V)

def scope (C : Clause V) : Finset V := C.image Prod.fst

abbrev External (F : Formula V) := Σ C : F, scope C.val

def extName {F : Formula V} (p : External F) : V := p.2.val

abbrev Copies (F : Formula V) (v : V) := {p : External F // extName p=v}
abbrev LinkCount (F : Formula V) (v : V) := Fintype.card (Copies F v)-3
abbrev Wire (F : Formula V) := External F ⊕ Σ v : V, Fin (LinkCount F v)

def wireName {F : Formula V} (w : Wire F) : V :=
  Sum.elim extName Sigma.fst w

def externalList (F : Formula V) (v : V) : List (Wire F) :=
  List.ofFn fun i => .inl ((Fintype.equivFin (Copies F v)).symm i).val

def internalList (F : Formula V) (v : V) : List (Wire F) :=
  List.ofFn fun i : Fin (LinkCount F v) => .inr ⟨v,i⟩

omit [Fintype V] in
theorem legalChain (F : Formula V) (v : V) :
    (internalList F v).length=(externalList F v).length-3 := by
  simp [internalList,externalList]

omit [Fintype V] in
theorem external_list_iff (F : Formula V) (v : V) (e : Wire F) :
    e∈externalList F v ↔ ∃ p : External F, extName p=v ∧ e=.inl p := by
  simp only [externalList,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,((Fintype.equivFin (Copies F v)).symm i).property,rfl⟩
  · rintro ⟨p,h,rfl⟩
    refine ⟨(Fintype.equivFin (Copies F v)) ⟨p,h⟩,?_⟩
    simp

omit [Fintype V] in
theorem internal_list_iff (F : Formula V) (v : V) (e : Wire F) :
    e∈internalList F v ↔ ∃ i : Fin (LinkCount F v), e=.inr ⟨v,i⟩ := by
  simp [internalList,List.mem_ofFn,eq_comm]

def equalityOK (F : Formula V) (w : Wire F→Bool) : Prop :=
  ∀ v, equalScalars w (chainScopes (externalList F v) (internalList F v))

omit [Fintype V] in
theorem equality_iff_common (F : Formula V) (w : Wire F→Bool) :
    equalityOK F w ↔ ∀ v, ∃ b, ∀ e : Wire F, wireName e=v → w e=b := by
  constructor
  · intro h v
    obtain ⟨b,he,hi⟩ := (chain_exact w _ _ (legalChain F v)).mp (h v)
    refine ⟨b,?_⟩
    rintro (p|⟨u,j⟩) hn
    · exact he _ ((external_list_iff F v _).mpr ⟨p,hn,rfl⟩)
    · change u=v at hn
      subst u
      exact hi _ ((internal_list_iff F v _).mpr ⟨j,rfl⟩)
  · intro h v
    obtain ⟨b,hb⟩ := h v
    apply (chain_exact w _ _ (legalChain F v)).mpr
    refine ⟨b,?_,?_⟩
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := (external_list_iff F v q).mp hq
      exact hb _ hp
    · intro q hq
      obtain ⟨j,rfl⟩ := (internal_list_iff F v q).mp hq
      exact hb _ rfl

def Used (F : Formula V) (v : V) : Prop := Nonempty (Copies F v)

omit [Fintype V] in
theorem wire_used (F : Formula V) (e : Wire F) : Used F (wireName e) := by
  rcases e with p|⟨v,i⟩
  · exact ⟨⟨p,rfl⟩⟩
  · have hcard : 0<Fintype.card (Copies F v) := by have hi := i.isLt; change i.val < Fintype.card (Copies F v)-3 at hi; omega
    exact Fintype.card_pos_iff.mp hcard

def literalPort {F : Formula V} {C : F} (l : V×Bool) (h : l∈C.val) : Wire F :=
  .inl ⟨C,⟨l.1,Finset.mem_image.mpr ⟨l,h,rfl⟩⟩⟩

def sourceOK (F : Formula V) (a : V→Bool) : Prop :=
  ∀ C : F, ∃ l∈C.val, a l.1=l.2

def graphOK (F : Formula V) (w : Wire F→Bool) : Prop :=
  equalityOK F w ∧ ∀ C : F, ∃ (l : V×Bool) (h : l∈C.val),
    w (literalPort (C:=C) l h)=l.2

def graphBits (F : Formula V) (a : V→Bool) : Wire F→Bool :=
  a∘wireName

omit [Fintype V] in
theorem source_graphBits (F : Formula V) (a : V→Bool) (h : sourceOK F a) :
    graphOK F (graphBits F a) := by
  constructor
  · apply (equality_iff_common F _).mpr
    intro v
    exact ⟨a v,fun e he => congrArg a he⟩
  · intro C
    obtain ⟨l,hl,H⟩ := h C
    exact ⟨l,hl,H⟩

def recover (F : Formula V) (w : Wire F→Bool)
    (u : {v : V // ¬Used F v}→Bool) (v : V) : Bool :=
  if hv : Used F v then w (.inl (Classical.choice hv).val) else u ⟨v,hv⟩

omit [Fintype V] in
theorem recover_wire (F : Formula V) (w : Wire F→Bool) (hw : equalityOK F w)
    (u : {v : V // ¬Used F v}→Bool) (e : Wire F) :
    recover F w u (wireName e)=w e := by
  let v := wireName e
  have hv : Used F v := wire_used F e
  obtain ⟨b,hb⟩ := (equality_iff_common F w).mp hw v
  change recover F w u v=w e
  rw [recover,dif_pos hv]
  exact (hb (.inl (Classical.choice hv).val) (Classical.choice hv).property).trans (hb e rfl).symm

omit [Fintype V] in theorem recover_source (F : Formula V) (w : Wire F→Bool) (hw : graphOK F w)
    (u : {v : V // ¬Used F v}→Bool) :
    sourceOK F (recover F w u) := by
  intro C
  obtain ⟨l,hl,he⟩ := hw.2 C
  exact ⟨l,hl,(recover_wire F w hw.1 u (literalPort (C:=C) l hl)).trans he⟩

/-- A genuine bijection: old-network wire solutions plus unused declared
bits give exactly the satisfying assignments of the source formula. -/
def sourceEquiv (F : Formula V) :
    {a : (V→Bool) // sourceOK F a} ≃
      {w : (Wire F→Bool) // graphOK F w} × ({v : V // ¬Used F v}→Bool) where
  toFun a := (⟨graphBits F a.val,source_graphBits F a.val a.property⟩, fun v => a.val v.val)
  invFun p := ⟨recover F p.1.val p.2,recover_source F p.1.val p.1.property p.2⟩
  left_inv a := by
    apply Subtype.ext
    funext v
    change recover F (graphBits F a.val) (fun v=>a.val v.val) v=a.val v
    unfold recover
    split
    · rename_i hv
      change a.val (extName (Classical.choice hv).val)=a.val v
      exact congrArg a.val (Classical.choice hv).property
    · rfl
  right_inv p := by
    rcases p with ⟨w,u⟩
    apply Prod.ext
    · apply Subtype.ext
      funext e
      exact recover_wire F w.val w.property.1 u e
    · funext v
      change recover F w.val u v.val=u v
      rw [recover,dif_neg v.property]

theorem count_unused_factor (F : Formula V) :
    Fintype.card {a : (V→Bool) // sourceOK F a} =
      Fintype.card {w : (Wire F→Bool) // graphOK F w} *
        2^(Fintype.card {v : V // ¬Used F v}) := by
  classical
  have H := Nat.card_congr (sourceEquiv F)
  rw [Nat.card_prod,Nat.card_fun] at H
  simpa only [Nat.card_eq_fintype_card,Fintype.card_bool] using H

def copies_partition (F : Formula V) : (Σ v : V, Copies F v) ≃ External F where
  toFun p := p.2.val
  invFun p := ⟨extName p,⟨p,rfl⟩⟩
  left_inv := by rintro ⟨v,⟨p,h⟩⟩; subst v; rfl
  right_inv _ := rfl

omit [Fintype V] in
theorem external_bound (F : Formula V) (k : ℕ) (hk : ∀ C : F, C.val.card≤k) :
    Fintype.card (External F)≤k*F.card := by
  rw [Fintype.card_sigma]
  calc
    (∑ C : F, Fintype.card (scope C.val)) ≤ ∑ C : F, k := by
      exact Finset.sum_le_sum fun C _=>by
        rw [Fintype.card_coe]
        exact (Finset.card_image_le).trans (hk C)
    _ = _ := by simp [Nat.mul_comm]

theorem old_wire_bound (F : Formula V) (k : ℕ) (hk : ∀ C : F, C.val.card≤k) :
    Fintype.card (Wire F)≤2*(k*F.card) := by
  rw [Fintype.card_sum]
  have hl : Fintype.card (Σ v : V, Fin (LinkCount F v)) =
      ∑ v : V, Fintype.card (Fin (LinkCount F v)) := Fintype.card_sigma
  rw [hl]
  have hsum : (∑ v : V, Fintype.card (Fin (LinkCount F v)))≤Fintype.card (External F) := by
    rw [←Fintype.card_congr (copies_partition F),Fintype.card_sigma]
    exact Finset.sum_le_sum (fun v _=>by simp)
  have ho := external_bound F k hk
  omega

theorem subdivided_padded_wire_bound (F : Formula V) (k : ℕ) (hk : ∀ C : F, C.val.card≤k) :
    Fintype.card ((Wire F×Bool) ⊕ Fin (Fintype.card V))≤
      4*(k*F.card)+Fintype.card V := by
  rw [Fintype.card_sum,Fintype.card_fin,subdivided_wires]
  have hw := old_wire_bound F k hk
  omega

#print axioms equality_iff_common
#print axioms sourceEquiv
#print axioms count_unused_factor
#print axioms external_bound
#print axioms old_wire_bound
#print axioms subdivided_padded_wire_bound
end
end SharpETH.Fixed
