import Paper7.AlgebraPermissionPureVertices

/-! Supply two distinct fresh repair vertices for every retained quadruple
simultaneously. All directed arcs used for either repair avoid the forbidden
graph, even after the additional small arena is excluded. -/

namespace Paper7.PermissionRepairVertices

open Finset PermissionSecretTour PermissionPureVertices
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
def banned (F : Finset (Arc V)) (x y : V) : Prop := ∃ e∈F, e.val=(x,y)

def neighbours (F : Finset (Arc V)) (x : V) : Finset V :=
  (F.filter (fun e=>e.val.1=x ∨ e.val.2=x)).image (fun e=>if e.val.1=x then e.val.2 else e.val.1)

omit [Fintype V] in
theorem neighbours_card (F : Finset (Arc V)) (x : V) : (neighbours F x).card≤degree F x :=
  (card_image_le).trans_eq (counts F x).symm

omit [Fintype V] in
theorem neighbours_cover (F : Finset (Arc V)) (x y : V) (h : banned F x y ∨ banned F y x) :
    y∈neighbours F x := by
  rcases h with ⟨e,he,eq⟩|⟨e,he,eq⟩
  · exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,Or.inl (congrArg Prod.fst eq)⟩,
      by simp [congrArg Prod.fst eq,congrArg Prod.snd eq]⟩
  · have ne : y≠x := by simpa [eq] using e.property
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,Or.inr (congrArg Prod.snd eq)⟩,
      by simp [congrArg Prod.fst eq,ne]⟩

omit [Fintype V] in
theorem distinct (pool : I→Finset V) (large : ∀ i, Fintype.card I≤(pool i).card) :
    ∃ f : I↪V, ∀ i, f i∈pool i := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨Function.Embedding.ofIsEmpty,fun i=>isEmptyElim i⟩
  | inr positive =>
    have more := Fintype.card_pos.trans_le (large (Classical.arbitrary I))
    obtain ⟨start,_⟩ := card_pos.mp more
    have partial_ (s : Finset I) : ∃ f : I→V, Set.InjOn f s ∧ ∀ i∈s, f i∈pool i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _=>start,by simpa only [coe_empty] using Set.injOn_empty (fun _ : I=>start),by simp⟩
      | insert a s fresh ih =>
        obtain ⟨f,inj,valid⟩ := ih
        have limit := card_le_univ (insert a s)
        rw [card_insert_of_notMem fresh] at limit
        obtain ⟨v,inPool,out⟩ := exists_mem_notMem_of_card_lt_card
          ((card_image_le (f:=f) (s:=s)).trans_lt (lt_of_lt_of_le (by omega : s.card<Fintype.card I) (large a)))
        let g (i:I) := if i=a then v else f i
        refine ⟨g,?_,?_⟩
        · intro x hx y hy eq
          by_cases X : x=a <;> by_cases Y : y=a
          · exact X.trans Y.symm
          · have hv : f y=v := by simpa [g,X,Y] using eq.symm
            exact False.elim (out (mem_image.mpr ⟨y,(mem_insert.mp hy).resolve_left Y,hv⟩))
          · have hv : f x=v := by simpa [g,X,Y] using eq
            exact False.elim (out (mem_image.mpr ⟨x,(mem_insert.mp hx).resolve_left X,hv⟩))
          · exact inj ((mem_insert.mp hx).resolve_left X) ((mem_insert.mp hy).resolve_left Y)
              (by simpa [g,X,Y] using eq)
        · intro i his
          by_cases h : i=a
          · simpa [g,h] using inPool
          · simpa [g,h] using valid i ((mem_insert.mp his).resolve_left h)
    obtain ⟨f,inj,each⟩ := partial_ univ
    exact ⟨⟨f,fun i j e=>inj (mem_univ i) (mem_univ j) e⟩,fun i=>each i (mem_univ i)⟩

theorem select {J : Type} [Fintype J] (F : Finset (Arc V)) (U : Finset V) (anchor : I→J→V) (d : ℕ)
    (deg : ∀ i j, degree F (anchor i j)≤d)
    (room : U.card+Fintype.card J*d+Fintype.card I≤Fintype.card V) :
    ∃ f : I↪V, ∀ i, f i∉U ∧ ∀ j, ¬banned F (anchor i j) (f i) ∧ ¬banned F (f i) (anchor i j) := by
  classical
  let lost (i:I) := U ∪ univ.biUnion (fun j=>neighbours F (anchor i j))
  let pool (i:I) := (lost i)ᶜ
  have each (i:I) : Fintype.card I≤(pool i).card := by
    have h : (univ.biUnion (fun j=>neighbours F (anchor i j))).card ≤ Fintype.card J*d := calc
      _ ≤ ∑ j, (neighbours F (anchor i j)).card := card_biUnion_le
      _ ≤ ∑ _j:J,d := sum_le_sum (fun j _=>(neighbours_card F _).trans (deg i j))
      _ = _ := by simp
    have cap := (card_union_le U (univ.biUnion (fun j=>neighbours F (anchor i j)))).trans (Nat.add_le_add_left h _)
    change Fintype.card I≤(lost i)ᶜ.card
    rw [card_compl]
    dsimp only [lost]
    omega
  obtain ⟨f,hf⟩ := distinct pool each
  refine ⟨f,fun i=>?_⟩
  have h : f i∉lost i := mem_compl.mp (hf i)
  have avoid (j:J) : f i∉neighbours F (anchor i j) :=
    fun e=>h (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,e⟩))
  exact ⟨fun e=>h (mem_union_left _ e),fun j=>⟨fun e=>avoid j (neighbours_cover _ _ _ (Or.inl e)),
    fun e=>avoid j (neighbours_cover _ _ _ (Or.inr e))⟩⟩

theorem pairs {N : ℕ} (F : Finset (Arc (Fin N))) (R : Finset (Fin N)) (anchor : I→Fin 4→Fin N)
    (pure : ∀ i j, beta*degree F (anchor i j)≤N)
    (arena : beta*R.card≤1010*N) (count : Fintype.card I≤N/20) :
    ∃ f : (I×Bool)↪Fin N, ∀ i l,
      f (i,l)∉R ∧ (∀ i' j, f (i,l)≠anchor i' j) ∧
      ∀ j, ¬banned F (anchor i j) (f (i,l)) ∧ ¬banned F (f (i,l)) (anchor i j) := by
  classical
  let entries := univ.image (fun p:I×Fin 4=>anchor p.1 p.2)
  let U := R∪entries
  have used : entries.card≤Fintype.card I*4 := by
    simpa only [entries,card_univ,Fintype.card_prod,Fintype.card_fin] using
      (card_image_le (s:=univ) (f:=fun p:I×Fin 4=>anchor p.1 p.2))
  have total := (card_union_le R entries).trans (Nat.add_le_add_left used _)
  have bud : U.card + Fintype.card (Fin 4)*(N/beta)+Fintype.card (I×Bool) ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    dsimp only [U]
    unfold beta at *
    omega
  obtain ⟨f,hf⟩ := select F U (fun p:I×Bool=>anchor p.1) (N/beta)
    (fun p j=>(Nat.le_div_iff_mul_le (by decide : 0<beta)).mpr ((Nat.mul_comm ..).trans_le (pure p.1 j))) bud
  refine ⟨f,fun i l=>?_⟩
  have h := hf (i,l)
  exact ⟨fun e=>h.1 (mem_union_left _ e),fun i' j e=>h.1 (mem_union_right _
    (mem_image.mpr ⟨(i',j),mem_univ _,e.symm⟩)),h.2⟩

#print axioms neighbours_cover
#print axioms select
#print axioms pairs

end Paper7.PermissionRepairVertices
