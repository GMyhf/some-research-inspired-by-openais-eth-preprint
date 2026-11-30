import Paper7.AlgebraPermissionCycleInsertion

/-! A cyclic ordering of an arbitrary finite, sufficiently dense
symmetric graph. A short near-cycle is grown with one free edge. After
closing it, each outside vertex fits into one of the remaining positions. -/

namespace Paper7.PermissionDenseCycle

open Finset Equiv PermissionCycleInsertion
open scoped Classical BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable (bad : V→Finset V) (d : ℕ) (bound : ∀x,(bad x).card≤d)
  (symm : ∀x y, y∈bad x ↔ x∈bad y)

def Good (L : List V) := ∀x∈L,L.formPerm x∉bad x

omit [Fintype V] in
private theorem wedge (L M : List V) (x y : V)
    (set : M.toFinset=insert y L.toFinset)
    (left : M.formPerm x=y) (right : M.formPerm y=L.formPerm x)
    (untouched : ∀z∈L,z≠x→M.formPerm z=L.formPerm z)
    (old : ∀z∈L,z≠x→L.formPerm z∉bad z)
    (first : y∉bad x) (last : L.formPerm x∉bad y) : Good bad M := by
  intro z hz
  have h : z∈insert y L.toFinset := set ▸ List.mem_toFinset.mpr hz
  rcases mem_insert.mp h with rfl|orig
  · rwa [right]
  · by_cases eq : z=x
    · subst z;rwa [left]
    · have inside := List.mem_toFinset.mp orig
      rw [untouched _ inside eq]; exact old _ inside eq

include bound in
theorem path (n : ℕ) (space : n+d<Fintype.card V) :
    ∃ L : List V, ∃ e∈L, L.Nodup ∧ L.toFinset.card=n+1 ∧
      ∀z∈L,z≠e→L.formPerm z∉bad z := by
  induction n with
  | zero =>
    letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let a := Classical.arbitrary V
    exact ⟨[a],a,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨L,e,inside,nd,size,good⟩ := ih (by omega)
    have small : (L.toFinset∪bad e).card<(univ:Finset V).card := by
      have h := (card_union_le L.toFinset (bad e)).trans (Nat.add_le_add_left (bound e) _)
      rw [card_univ];omega
    obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card small
    have fresh : v∉L := fun h=>out (mem_union_left _ (List.mem_toFinset.mpr h))
    have first : v∉bad e := fun h=>out (mem_union_right _ h)
    obtain ⟨M,nm,set,left,_,other⟩ := «after» L nd e v inside fresh
    have Mv : v∈M := List.mem_toFinset.mp (set.symm ▸ mem_insert_self v L.toFinset)
    refine ⟨M,v,Mv,nm,?_,?_⟩
    · rw [set,card_insert_of_notMem (by simpa only [List.mem_toFinset] using fresh),size]
    · intro z hz ne
      have orig := List.mem_toFinset.mp ((mem_insert.mp (set ▸ List.mem_toFinset.mpr hz)).resolve_left ne)
      by_cases eq : z=e
      · subst z;rwa [left]
      · rw [other _ orig eq];exact good _ orig eq

include bound symm in
theorem seed (space : 4*d+1<Fintype.card V) :
    ∃ L : List V, L.Nodup ∧ 2*d<L.toFinset.card ∧ Good bad L := by
  obtain ⟨L,e,inside,nd,size,old⟩ := path bad d bound (2*d) (by omega)
  let w := L.formPerm e
  have small : (L.toFinset∪bad e∪bad w).card<(univ:Finset V).card := by
    have h := card_union_le (L.toFinset∪bad e) (bad w)
    have j := card_union_le L.toFinset (bad e)
    rw [card_univ]
    have p := bound e;have q := bound w;omega
  obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card small
  have fresh : v∉L := fun h=>out (mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr h)))
  have first : v∉bad e := fun h=>out (mem_union_left _ (mem_union_right _ h))
  have last : w∉bad v := fun h=>out (mem_union_right _ ((symm w v).mpr h))
  obtain ⟨M,nm,set,left,right,other⟩ := «after» L nd e v inside fresh
  refine ⟨M,nm,?_,wedge bad L M e v set left right other old first last⟩
  rw [set,card_insert_of_notMem (by simpa only [List.mem_toFinset] using fresh),size]
  omega

include bound symm in
omit [Fintype V] in
theorem enlarge (L : List V) (nd : L.Nodup) (good : Good bad L) (space : 2*d<L.toFinset.card) (v : V)
    (fresh : v∉L) : ∃ M : List V, M.Nodup ∧ M.toFinset=insert v L.toFinset ∧ Good bad M := by
  let avoid := (bad v) ∪ (bad v).map L.formPerm.symm.toEmbedding
  have small : avoid.card<L.toFinset.card := by
    have h := card_union_le (bad v) ((bad v).map L.formPerm.symm.toEmbedding)
    rw [card_map] at h
    have p := bound v
    change ((bad v) ∪ (bad v).map L.formPerm.symm.toEmbedding).card < _
    omega
  obtain ⟨e,inset,out⟩ := exists_mem_notMem_of_card_lt_card small
  have first : v∉bad e := fun h=>out (mem_union_left _ ((symm e v).mp h))
  have last : L.formPerm e∉bad v := fun h=>out (mem_union_right _
    (mem_map.mpr ⟨L.formPerm e,h,L.formPerm.symm_apply_apply _⟩))
  obtain ⟨M,nm,set,left,right,other⟩ := «after» L nd e v (List.mem_toFinset.mp inset) fresh
  exact ⟨M,nm,set,wedge bad L M e v set left right other (fun z h _=>good z h) first last⟩

include bound symm in
theorem cycle (space : 4*d+1<Fintype.card V) :
    ∃ L : List V, L.Nodup ∧ L.toFinset=univ ∧ Good bad L := by
  obtain ⟨L,nd,base,good⟩ := seed bad d bound symm space
  let a := L.toFinset.card
  have apos : 2*d<a := base
  have all (t:ℕ) (lim : a+t≤Fintype.card V) :
      ∃ M : List V,M.Nodup ∧ M.toFinset.card=a+t ∧ Good bad M := by
    induction t with
    | zero => exact ⟨L,nd,rfl,good⟩
    | succ t ih =>
      obtain ⟨M,nm,size,ok⟩ := ih (by omega)
      have room : M.toFinset.card<(univ:Finset V).card := by rw [card_univ];omega
      obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card room
      have fresh : v∉M := fun h=>out (List.mem_toFinset.mpr h)
      obtain ⟨T,nt,set,full⟩ := enlarge bad d bound symm M nm ok (by omega) v fresh
      refine ⟨T,nt,?_,full⟩
      rw [set,card_insert_of_notMem out,size];omega
  have max_ : a≤Fintype.card V := card_le_univ _
  obtain ⟨M,nm,size,ok⟩ := all (Fintype.card V-a) (by omega)
  exact ⟨M,nm,eq_univ_of_card _ (by omega),ok⟩

include bound symm in
theorem permutation (space : 4*d+1<Fintype.card V) :
    ∃ p : CycleCompletion.Spanning V, ∀v,p.val v∉bad v := by
  obtain ⟨L,nd,all,good⟩ := cycle bad d bound symm space
  have mem (v:V) : v∈L := List.mem_toFinset.mp (all.symm ▸ mem_univ v)
  have eq : {x | x∈L}=Set.univ := by ext x;simp [mem]
  exact ⟨⟨L.formPerm,eq ▸ nd.isCycleOn_formPerm⟩,fun v=>good v (mem v)⟩

#print axioms seed
#print axioms enlarge
#print axioms permutation

end Paper7.PermissionDenseCycle
