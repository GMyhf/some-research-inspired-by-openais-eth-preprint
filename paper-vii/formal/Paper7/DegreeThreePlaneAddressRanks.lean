import Paper7.DegreeThreePlaneSourceProgram
import Mathlib.Data.Finset.Sort

/-! The true owner-bank key has distinct values on the original occurrence
addresses. Counting its strict predecessors gives an explicit permutation.
The source schedule traverses this very permutation, including no occurrences. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open scoped Classical BigOperators
open Finset
abbrev Input:=Compiler.Input
abbrev A (p:Input):=Fin (Compiler.count p)
def key (p:Input) (i:A p):ℕ:=Compiler.count p*(Compiler.owner p i).val+i.val
theorem key_inj (p:Input):Function.Injective (key p):=by
  intro i j eq
  have h:=congrArg (fun n=>n%Compiler.count p) eq
  simpa only [key,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Fin.val_inj] using h
def under (p:Input) (i:A p):Finset (A p):=univ.filter (fun j=>key p j<key p i)
@[simp] theorem mem_under (p:Input) (i j:A p):j∈under p i ↔ key p j<key p i:=by simp [under]
def rank (p:Input) (i:A p):A p:=⟨(under p i).card,by
  rw [←Fintype.card_fin (Compiler.count p),←Finset.card_univ]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff.mpr ⟨i,?_,?_⟩
  · simp
  · exact Finset.subset_univ _⟩
theorem rank_lt {p:Input} {i j:A p} (h:key p i<key p j):rank p i<rank p j:=by
  change (under p i).card<(under p j).card
  apply Finset.card_lt_card
  refine Finset.ssubset_iff.mpr ⟨i,?_,?_⟩
  · simp
  · apply Finset.insert_subset ((mem_under ..).mpr h)
    intro t ht;exact (mem_under ..).mpr (((mem_under ..).mp ht).trans h)
theorem rank_cmp (p:Input) (i j:A p):rank p i<rank p j ↔ key p i<key p j:=by
  constructor
  · intro h
    rcases lt_trichotomy (key p i) (key p j) with yes|eq|no
    · exact yes
    · apply False.elim;exact (ne_of_lt h) (congrArg (rank p) (key_inj p eq))
    · exact (asymm h (rank_lt no)).elim
  · exact rank_lt
theorem rank_inj (p:Input):Function.Injective (rank p):=by
  intro i j eq;apply key_inj
  rcases lt_trichotomy (key p i) (key p j) with lt|e|gt
  · exact ((ne_of_lt (rank_lt lt)) eq).elim
  · exact e
  · exact ((ne_of_lt (rank_lt gt)) eq.symm).elim
def order (p:Input):A p≃A p:=(Equiv.ofBijective (rank p) (Finite.injective_iff_bijective.mp (rank_inj p))).symm
@[simp] theorem rank_order (p:Input) (j:A p):rank p (order p j)=j:=by
  let e:=Equiv.ofBijective (rank p) (Finite.injective_iff_bijective.mp (rank_inj p))
  exact e.apply_symm_apply j
@[simp] theorem order_rank (p:Input) (i:A p):order p (rank p i)=i:=Equiv.symm_apply_apply _ _
theorem order_lt (p:Input) {i j:A p} (lt:i<j):key p (order p i)<key p (order p j):=
  (rank_cmp p _ _).mp (by simpa only [rank_order] using lt)
def ordered (p:Input):List (A p):=List.ofFn (order p)
theorem ordered_eq_sort (p:Input):ordered p=(List.finRange (Compiler.count p)).mergeSort (fun a b=>decide (key p a≤key p b)):=by
  let rel:=fun a b:A p=>key p a≤key p b
  letI:IsAntisymm (A p) rel:=⟨fun _ _ h f=>key_inj p (le_antisymm h f)⟩
  apply List.eq_of_perm_of_sorted (r:=rel)
  · rw [ordered,List.ofFn_eq_map]
    exact (Equiv.Perm.map_finRange_perm (order p)).trans (List.mergeSort_perm _ _).symm
  · apply List.pairwise_ofFn.mpr;intro i j h;exact (order_lt p h).le
  · exact Sweep.increasing (key p) _
theorem route_eq (p:Input):(Occurrence.route p.T).reverse=(ordered p).map (Occurrence.item p.T):=by
  let f:=Occurrence.item p.T
  have start:p.T.pairs=(List.finRange (Compiler.count p)).map f:=List.ofFn_eq_map ..
  rw [Occurrence.route,List.reverse_reverse,start,ordered_eq_sort]
  symm;apply List.map_mergeSort
  intro a _ b _
  simp only [Occurrence.item_origin,key,Compiler.count,Compiler.owner]
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.route_eq

