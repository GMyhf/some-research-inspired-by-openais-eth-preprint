import Paper7.FourCloneMomentDegree
import Paper7.FourCloneMomentOriginalIncidence

/-! The support used by a printed endpoint word includes its physical
tail and the one or two primitive head blocks read by this vertex.
An exterior matching key has at most two endpoint pins. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF LocalLaw
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K)
def atSite (n:Site G):Finset (Key G K):=insert (.inl n) (support G key (role G n))
omit [Fintype V] in
theorem site_count (n:Site G):(atSite G key n).card≤3:=by
  apply (Finset.card_insert_le ..).trans
  suffices h:(support G key (role G n)).card≤2 by omega
  cases role G n with
  | plain _ | exterior _=>simp [support]
  | subdivision _ | privateClone _=>exact Finset.card_le_two
omit [Fintype V] in
theorem site_sees {k:ℕ} (n:Site G):Sees (atSite G key n) (fun x:Key G K→Tape k=>label G key x n):=by
  intro x y agree;funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact sample_sees G key (role G n) (fun j=>(x j).2) (fun j=>(y j).2) (fun j mem=>
      congrArg Prod.snd (agree j (Finset.mem_insert_of_mem mem)))
  · exact congrFun (congrArg Prod.fst (agree (.inl n) (Finset.mem_insert_self ..))) j
def special (v:V):Finset (Site G):={.inl (pin G v),.inr (.inl (v,0)),.inr (.inr (.inl v))}
def users:Key G K→Finset (Site G)
  | .inl n=>{n}
  | .inr (.inl v)=>special G v
  | .inr (.inr j)=>(Finset.univ.filter (fun v=>key v=j)).biUnion (special G)
def twoPins:Prop:=∀j,(Finset.univ.filter (fun v=>key v=j)).card≤2
omit [DecidableEq V] in
theorem user_count (pairs:twoPins key) (j:Key G K):(users G key j).card≤6:=by
  have small(v:V):(special G v).card≤3:=Finset.card_le_three
  rcases j with n|j
  · simp [users]
  · rcases j with v|j
    · exact (small v).trans (by decide)
    · apply Finset.card_biUnion_le.trans
      calc _≤∑v∈Finset.univ.filter (fun v=>key v=j),3:=Finset.sum_le_sum (fun v _=>small v)
           _≤6:=by simpa using Nat.mul_le_mul_right 3 (pairs j)
omit [DecidableEq V] in
theorem special_user (v:V) (n:Site G) (mem:n∈special G v):
    n∈users G key (.inr (.inl v)) ∧ n∈users G key (.inr (.inr (key v))):=by
  exact ⟨mem,Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,mem⟩⟩
theorem lists (n:Site G) (j:Key G K) (mem:j∈atSite G key n):n∈users G key j:=by
  rcases Finset.mem_insert.mp mem with rfl|h
  · simp [users]
  · have plain (eq_:role G n=Kind.plain n):n∈users G key j:=by
      simp only [eq_,support,Finset.mem_singleton] at h;subst j;simp [users]
    rcases n with p|c
    · rcases p with v|p
      · have a:=special_user G key v (.inl (pin G v)) (by simp [special])
        simp only [role,support,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl;exact a.2;exact a.1
      · exact plain (by cases p <;>rfl)
    · rcases c with ⟨v,i⟩|c
      · by_cases hit:i=0
        · subst i
          have a:=special_user G key v (.inr (.inl (v,0))) (by simp [special])
          change j∈({Sum.inr (Sum.inr (key v)),Sum.inr (Sum.inl v)}:Finset (Key G K)) at h
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          rcases h with rfl|rfl;exact a.2;exact a.1
        · exact plain (by simp [role,hit])
      · rcases c with v|c
        · have a:=special_user G key v (.inr (.inr (.inl v))) (by simp [special])
          simp only [role,support,Finset.mem_singleton] at h;subst j;exact a.2
        · exact plain (by cases c <;>rfl)
variable (regular:∀v,GraphCutMoments.degree G v=3)
def atWire (e:Wire G):Finset (Key G K):=atSite G key (.inl e.1)∪atSite G key (.inr (owner G regular e))
omit [Fintype V] in
theorem wire_count (e:Wire G):(atWire G key regular e).card≤6:=
  (Finset.card_union_le ..).trans (Nat.add_le_add (site_count G key _) (site_count G key _))
omit [Fintype V] in
theorem wire_sees {k:ℕ} (e:Wire G):Sees (atWire G key regular e) (fun x:Key G K→Tape k=>wire G key regular x e):=by
  intro x y h;apply Prod.ext
  · apply site_sees G key _ x y;intro j hj;exact h _ (Finset.mem_union_left _ hj)
  · apply site_sees G key _ x y;intro j hj;exact h _ (Finset.mem_union_right _ hj)
def touch (j:Key G K):Finset (Wire G):=(users G key j).biUnion (incidence G)
include regular in
theorem touched_count (pairs:twoPins key) (j:Key G K):(touch G key j).card≤72:=by
  apply Finset.card_biUnion_le.trans
  calc _≤∑_v∈users G key j,12:=Finset.sum_le_sum (fun v _=>degree_bound G regular v)
       _≤72:=by simpa using Nat.mul_le_mul_right 12 (user_count G key pairs j)
theorem touched (e:Wire G) (j:Key G K) (h:j∈atWire G key regular e):e∈touch G key j:=by
  apply Finset.mem_biUnion.mpr
  rcases Finset.mem_union.mp h with l|r
  · exact ⟨_,lists G key _ _ l,(incident G regular e).1⟩
  · exact ⟨_,lists G key _ _ r,(incident G regular e).2⟩
def neighbors (e:Wire G):Finset (Wire G):=(atWire G key regular e).biUnion (touch G key)
theorem neighbor_count (pairs:twoPins key) (e:Wire G):(neighbors G key regular e).card≤432:=by
  apply Finset.card_biUnion_le.trans
  calc _≤∑_j∈atWire G key regular e,72:=Finset.sum_le_sum (fun j _=>touched_count G key regular pairs j)
       _≤432:=by simpa using Nat.mul_le_mul_right 72 (wire_count G key regular e)
theorem separate (e f:Wire G) (outside:f∉neighbors G key regular e):
    Disjoint (atWire G key regular e) (atWire G key regular f):=by
  apply Finset.disjoint_left.mpr;intro j hj h
  exact outside (Finset.mem_biUnion.mpr ⟨j,hj,touched G key regular f j h⟩)
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.neighbor_count
#print axioms Paper7.FourCloneMoment.Label.separate
