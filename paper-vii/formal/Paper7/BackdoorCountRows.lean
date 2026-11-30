import Paper7.QuadraticVerifierRankStream
import Paper7.QuadraticVerifierBackdoorDecision
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Materialize each quadratic branch from its explicit sparse ANF.
Only the listed monomials are visited. The branch's fixed coordinates
are enforced by actual affine rows, which enter rank elimination too. -/

namespace Paper7.QuadraticVerifier.BackdoorCount
open RankReduction
open scoped BigOperators

abbrev Support (n : ℕ) := Finset (Fin n)
abbrev Input (n r : ℕ) := Fin r → List (Support n)

def ones (x : X n) : Support n := Finset.univ.filter (fun i => x i=1)
@[simp] theorem mem_ones (x : X n) (i : Fin n) : i∈ones x ↔ x i=1 := by simp [ones]

def constant (b : F) : Poly n := poly b (fun _ => 0) (fun _ _ => 0)
def coordinate (i : Fin n) : Affine n := affine 0 (fun j => if i=j then 1 else 0)

theorem const_eval (b : F) (x : X n) : (constant b).eval x=b := by simp [constant,Poly.eval,dot,bil]
theorem coord_eval (i : Fin n) (x : X n) : (coordinate i).eval x=x i := by
  simp [coordinate,Affine.eval,dot,ite_mul]

def fromList : List (Fin n) → Poly n
  | [] => constant 1
  | [i] => (constant 0).addProduct (affine 1 (fun _ => 0)) (coordinate i)
  | [i,j] => (constant 0).addProduct (coordinate i) (coordinate j)
  | _ => constant 0

theorem fromList_eval (v : List (Fin n)) (small : v.length≤2) (x : X n) :
    (fromList v).eval x=(v.map x).prod := by
  rcases v with _ | ⟨i,v⟩
  · simp [fromList,const_eval]
  rcases v with _ | ⟨j,v⟩
  · have unit : (affine 1 (fun _ : Fin n => 0)).eval x=1 := by simp [Affine.eval,dot]
    simp [fromList,addProduct_eval,const_eval,coord_eval,unit]
  rcases v with _ | ⟨k,v⟩
  · simp [fromList,addProduct_eval,const_eval,coord_eval]
  · simp at small

def monomial (U : Support n) := fromList (U.sort (·≤·))

theorem mono_eval (U : Support n) (small : U.card≤2) (x : X n) :
    (monomial U).eval x=∏ i∈U,x i := by
  rw [monomial,fromList_eval _ (by simpa only [Finset.length_sort] using small)]
  simpa only [Finset.sort_toFinset] using (List.prod_toFinset x (Finset.sort_nodup (·≤·) U)).symm

def leafTerm (B z U : Support n) : Poly n :=
  if U∩B⊆z then monomial (U\B) else constant 0

theorem leafTerm_eval (B z U : Support n) (small : (U\B).card≤2)
    (x : X n) (fixed : ones x ∩ B=z) : (leafTerm B z U).eval x=∏ i∈U,x i := by
  unfold leafTerm
  split_ifs with alive
  · have all : ∀ i∈U∩B,x i=1 := by
      intro i hi; exact (mem_ones x i).mp (Finset.mem_inter.mp (fixed ▸ alive hi)).1
    have factors : (∏ i∈U\B,x i)*(∏ i∈U∩B,x i) = ∏ i∈U,x i := by
      rw [←Finset.prod_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),Finset.sdiff_union_inter]
    rw [mono_eval _ small]
    rwa [Finset.prod_eq_one all,mul_one] at factors
  · obtain ⟨i,hi,no⟩ := Finset.not_subset.mp alive
    have zero : x i=0 := (field_zero_or_one _).resolve_right (fun yes =>
      no (fixed ▸ Finset.mem_inter.mpr ⟨(mem_ones x i).mpr yes,(Finset.mem_inter.mp hi).2⟩))
    rw [const_eval,Finset.prod_eq_zero (Finset.mem_inter.mp hi).1 zero]

def sparseEval (L : List (Support n)) (x : X n) : F := (L.map (fun U => ∏ i∈U,x i)).sum

def leafRow (B z : Support n) : List (Support n) → Poly n
  | [] => constant 0
  | U::us => plus (leafTerm B z U) (leafRow B z us)

theorem leafRow_eval (B z : Support n) (L : List (Support n)) (small : ∀ U∈L,(U\B).card≤2)
    (x : X n) (fixed : ones x ∩ B=z) : (leafRow B z L).eval x=sparseEval L x := by
  induction L with
  | nil => simp [leafRow,const_eval,sparseEval]
  | cons U us ih =>
    rw [leafRow,plus_eval,leafTerm_eval B z U (small _ List.mem_cons_self) x fixed,
      ih (fun V h => small _ (List.mem_cons_of_mem _ h))]
    rfl

def pin (z : Support n) (i : Fin n) : Poly n :=
  plus (constant (if i∈z then 1 else 0)) (fromList [i])

theorem pin_zero (z : Support n) (i : Fin n) (x : X n) :
    (pin z i).eval x=0 ↔ (i∈ones x ↔ i∈z) := by
  have one := fromList_eval [i] (by simp) x
  simp only [List.map_singleton,List.prod_singleton] at one
  rw [pin,plus_eval,const_eval,one,CharTwo.add_eq_zero,mem_ones]
  by_cases h : i∈z
  · simp [h,eq_comm]
  · simp only [h,if_false,iff_false]
    rcases field_zero_or_one (x i) with h | h <;> simp [h]

def pinRows (B z : Support n) := (B.sort (·≤·)).map (pin z)

theorem pins_correct (B z : Support n) (hz : z⊆B) (x : X n) :
    Holds (pinRows B z) x ↔ ones x ∩ B=z := by
  simp only [Holds,pinRows,List.forall_mem_map,Finset.mem_sort,pin_zero]
  constructor
  · intro all; ext i
    rw [Finset.mem_inter]
    constructor
    · exact fun ⟨on,inc⟩ => (all i inc).mp on
    · exact fun on => ⟨(all i (hz on)).mpr on,hz on⟩
  · intro eq i hi
    have same := Finset.ext_iff.mp eq i
    simpa only [Finset.mem_inter,hi,and_true] using same

def leafRows (L : Input n r) (B z : Support n) :=
  (List.ofFn (fun i => leafRow B z (L i))) ++ pinRows B z

def satisfies (L : Input n r) (x : X n) := ∀ i,sparseEval (L i) x=0

theorem leaf_correct (L : Input n r) (B z : Support n) (hz : z⊆B)
    (small : ∀ j U, U∈L j → (U\B).card≤2) (x : X n) :
    Holds (leafRows L B z) x ↔ satisfies L x ∧ ones x ∩ B=z := by
  have split : Holds (leafRows L B z) x ↔ (∀ j,(leafRow B z (L j)).eval x=0) ∧ Holds (pinRows B z) x := by
    constructor
    · intro h
      exact ⟨fun j => h _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)),
        fun q hq => h q (List.mem_append_right _ hq)⟩
    · rintro ⟨all,pinned⟩ q hq
      rcases List.mem_append.mp hq with ht | ht
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht; exact all j
      · exact pinned q ht
  rw [split,pins_correct B z hz]
  constructor
  · rintro ⟨all,fixed⟩
    exact ⟨fun j => (leafRow_eval B z (L j) (small j) x fixed).symm.trans (all j),fixed⟩
  · rintro ⟨all,fixed⟩
    exact ⟨fun j => (leafRow_eval B z (L j) (small j) x fixed).trans (all j),fixed⟩

end Paper7.QuadraticVerifier.BackdoorCount

#print axioms Paper7.QuadraticVerifier.BackdoorCount.leaf_correct
