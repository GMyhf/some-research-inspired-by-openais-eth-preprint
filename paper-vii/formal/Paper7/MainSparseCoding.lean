import Paper7.MainSparseTree
import Mathlib.Data.Finset.Powerset

/-! A node of the actual tree is encoded by its depth and its positions
of rare choices. This counts nodes, including all internal nodes. -/

namespace Paper7.MainSparse
open scoped BigOperators

def trueSet : List Bool→Finset ℕ
  | [] => ∅
  | b::xs => if b then insert 0 ((trueSet xs).image Nat.succ) else (trueSet xs).image Nat.succ

theorem trueSet_succ (b:Bool) (xs:List Bool) (i:ℕ) :
    i+1∈trueSet (b::xs) ↔ i∈trueSet xs := by cases b <;> simp [trueSet]

theorem trueSet_zero (b:Bool) (xs:List Bool) : 0∈trueSet (b::xs) ↔ b=true := by
  cases b <;> simp [trueSet]

theorem trueSet_size (xs:List Bool) : (trueSet xs).card=xs.countP id := by
  induction xs with
  | nil => simp [trueSet]
  | cons b xs ih =>
    have novel : 0∉(trueSet xs).image Nat.succ := by simp
    cases b <;> simp [trueSet,novel,Finset.card_image_of_injective _ Nat.succ_injective,ih]

theorem trueSet_lt (xs:List Bool) {i:ℕ} (hit:i∈trueSet xs) : i<xs.length := by
  induction xs generalizing i with
  | nil => simp [trueSet] at hit
  | cons b xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have lt := ih ((trueSet_succ b xs i).mp hit)
      simpa using lt

theorem path_encode_inj (xs ys:List Bool) (sz:xs.length=ys.length) (eq:trueSet xs=trueSet ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using sz.symm
  | cons b xs ih =>
    cases ys with
    | nil => simp at sz
    | cons c ys =>
      have bit : b=true ↔ c=true := (trueSet_zero b xs).symm.trans ((congrArg (0∈·) eq).to_iff.trans (trueSet_zero c ys))
      have val : b=c := by cases b <;> cases c <;> simp_all
      have rest : trueSet xs=trueSet ys := by
        ext i
        rw [←trueSet_succ b xs i,eq,trueSet_succ]
      exact congrArg₂ List.cons val (ih ys (by simpa using sz) rest)

def supports (D L:ℕ) := (Finset.range D).powerset.filter (fun s => s.card≤L)

theorem support_count (D L:ℕ) : (supports D L).card=∑i∈Finset.range (L+1),D.choose i := by
  let S := supports D L
  have fits (s:Finset ℕ) (member:s∈S) : s.card∈Finset.range (L+1) :=
    Finset.mem_range_succ_iff.mpr (Finset.mem_filter.mp member).2
  have fiber (i:ℕ) (hi:i∈Finset.range (L+1)) : S.filter (fun s => s.card=i)=(Finset.range D).powersetCard i := by
    ext s
    simp only [S,supports,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    have cap := Finset.mem_range_succ_iff.mp hi
    grind
  calc
    _ = ∑i∈Finset.range (L+1),(S.filter (fun s => s.card=i)).card := by
      simpa using (Finset.sum_fiberwise_of_maps_to (g := Finset.card) fits (fun _ => (1:ℕ))).symm
    _ = _ := Finset.sum_congr rfl (fun i h => by rw [fiber i h,Finset.card_powersetCard,Finset.card_range])

theorem nodes_code_bound {V:Type} (tree:Tree V) (D L:ℕ)
    (budget:∀x∈tree.paths,x.length≤D ∧ x.countP id≤L) :
    tree.nodes≤(D+1)*∑i∈Finset.range (L+1),D.choose i := by
  let code (x:List Bool) := (x.length,trueSet x)
  have inj : Function.Injective code := fun x y e => path_encode_inj x y (congrArg Prod.fst e) (congrArg Prod.snd e)
  have cover : tree.paths.image code ⊆ (Finset.range (D+1))×ˢ(supports D L) := by
    intro pair member
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨length,rare⟩ := budget x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range_succ_iff.mpr length,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun i hi => Finset.mem_range.mpr ((trueSet_lt x hi).trans_le length)),
        (trueSet_size x) ▸ rare⟩⟩
  simpa [Finset.card_image_of_injective _ inj,Tree.path_count,support_count] using Finset.card_le_card cover

theorem sparsify_nodes {V:Type} [Fintype V] [DecidableEq V] (F:Form V) (k M:ℕ) (m:2≤M)
    (width:widthAtMost F k) :
    let D := depthConstant k M*Fintype.card V
    let L := (rareConstant k*Fintype.card V)/M
    (sparsify F k M).nodes≤(D+1)*∑i∈Finset.range (L+1),D.choose i := by
  apply nodes_code_bound
  intro x hx
  have b := sparsify_path F k M m width x hx
  exact ⟨b.1,(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using b.2)⟩

end Paper7.MainSparse

#print axioms Paper7.MainSparse.sparsify_nodes
