import Paper7.BackdoorCountRows

/-! Each leaf supplies only the unpinned original variables to C2.
Their increasing coordinate order, the reconstruction map, and every
sparse term that contributes to the actual dense quadratic rows are explicit. -/

namespace Paper7.QuadraticVerifier.BackdoorCount
open RankReduction
open scoped BigOperators

def freeIndex (B : Support n) : Fin Bᶜ.card ↪ Fin n := (Bᶜ.orderEmbOfFin rfl).toEmbedding

def freePart (B U : Support n) : Support Bᶜ.card :=
  Finset.univ.filter (fun i => freeIndex B i ∈ U)

theorem free_map (B U : Support n) : (freePart B U).map (freeIndex B)=U\B := by
  ext i
  simp only [Finset.mem_map,freePart,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
  constructor
  · rintro ⟨j,h,rfl⟩; exact ⟨h,Finset.mem_compl.mp (Bᶜ.orderIsoOfFin rfl j).property⟩
  · rintro ⟨h,off⟩
    let v : ↥Bᶜ := ⟨i,Finset.mem_compl.mpr off⟩
    let j := (Bᶜ.orderIsoOfFin rfl).symm v
    have eq : freeIndex B j=i := congrArg Subtype.val ((Bᶜ.orderIsoOfFin rfl).apply_symm_apply v)
    exact ⟨j,eq ▸ h,eq⟩

def gather (B : Support n) (x : X n) : X Bᶜ.card := fun j => x (freeIndex B j)

def merge (B z : Support n) (y : X Bᶜ.card) (i : Fin n) : F :=
  if h : i∈Bᶜ then y ((Bᶜ.orderIsoOfFin rfl).symm ⟨i,h⟩) else if i∈z then 1 else 0

theorem gather_merge (B z : Support n) (y : X Bᶜ.card) : gather B (merge B z y)=y := by
  funext i
  have h : freeIndex B i∈Bᶜ := (Bᶜ.orderIsoOfFin rfl i).property
  change (if hp : freeIndex B i ∈ Bᶜ then y ((Bᶜ.orderIsoOfFin rfl).symm ⟨_,hp⟩) else _) = y i
  rw [dif_pos h]
  exact congrArg y ((Bᶜ.orderIsoOfFin rfl).symm_apply_apply i)

theorem merge_fixed (B z : Support n) (hz : z⊆B) (y : X Bᶜ.card) : ones (merge B z y) ∩ B=z := by
  ext i
  by_cases inside : i∈B
  · simp [inside,merge]
  · have no : i∉z := fun h => inside (hz h)
    simp [inside,no]

theorem merge_gather (B z : Support n) (x : X n) (fixed : ones x∩B=z) : merge B z (gather B x)=x := by
  funext i
  by_cases h : i∈Bᶜ
  · rw [merge,dif_pos h]
    exact congrArg x (congrArg Subtype.val ((Bᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i,h⟩))
  · have inside : i∈B := by simpa using h
    have same : i∈z ↔ x i=1 := by rw [←fixed]; simp [inside]
    rw [merge,dif_neg h]
    by_cases eq : x i=1
    · rw [if_pos (same.mpr eq),eq]
    · rw [if_neg (fun nz => eq (same.mp nz)),(field_zero_or_one _).resolve_right eq]

def compactTerm (B z U : Support n) : Poly Bᶜ.card :=
  if U∩B⊆z then monomial (freePart B U) else constant 0

theorem compactTerm_eval (B z U : Support n) (small : (U\B).card≤2) (x : X n) :
    (compactTerm B z U).eval (gather B x)=(leafTerm B z U).eval x := by
  unfold compactTerm leafTerm
  split_ifs
  · have card : (freePart B U).card=(U\B).card := (Finset.card_map _).symm.trans (congrArg Finset.card (free_map B U))
    rw [mono_eval _ (card ▸ small),mono_eval _ small,←free_map B U,Finset.prod_map]
    rfl
  · rw [const_eval,const_eval]

def compactRow (B z : Support n) : List (Support n) → Poly Bᶜ.card
  | [] => constant 0
  | U::us => plus (compactTerm B z U) (compactRow B z us)

theorem compactRow_eval (B z : Support n) (L : List (Support n)) (small : ∀U∈L,(U\B).card≤2) (x : X n) :
    (compactRow B z L).eval (gather B x)=(leafRow B z L).eval x := by
  induction L with
  | nil => simp [compactRow,leafRow,const_eval]
  | cons U us ih =>
    rw [compactRow,leafRow,plus_eval,plus_eval,compactTerm_eval B z U (small _ List.mem_cons_self),
      ih (fun V h => small _ (List.mem_cons_of_mem _ h))]

def compactRows (L : Input n r) (B z : Support n) := List.ofFn (fun i => compactRow B z (L i))

theorem compact_correct (L : Input n r) (B z : Support n) (small : ∀j U,U∈L j → (U\B).card≤2)
    (x : X n) (fixed : ones x∩B=z) : Holds (compactRows L B z) (gather B x) ↔ satisfies L x := by
  have eq (j : Fin r) := (compactRow_eval B z (L j) (small j) x).trans (leafRow_eval B z (L j) (small j) x fixed)
  constructor
  · intro all j; exact (eq j).symm.trans (all _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · intro all q h; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact (eq j).trans (all j)

end Paper7.QuadraticVerifier.BackdoorCount

#print axioms Paper7.QuadraticVerifier.BackdoorCount.compact_correct
#print axioms Paper7.QuadraticVerifier.BackdoorCount.merge_gather
