import Paper7.NormalBarrierSparseWalshCIOutput
import Paper7.NormalBarrierSparseWalshCIWidths

/-! Magnitudes at individual recursive inserts, including proper
suffixes of the source key list and of the chosen-bin list.
Residual scores are sums of nonnegative masses, so the same bound
covers all partially accumulated scores. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open QuadraticVerifier Finset Trie Storage Condenser Decoder
open scoped BigOperators Classical
local instance (priority := 10000) accumulatorEq {n : ℕ} : DecidableEq (X n) := Classical.decEq _

theorem point_mass {I : Type*} [Fintype I] (x : I→ℤ) (i : I) : |x i|≤l1 x :=
  single_le_sum (s:=univ) (f:=fun j=>|x j|) (fun _ _=>abs_nonneg _) (mem_univ i)

theorem selected_abs (f : Option (Fin w)) (x : X w→ℤ) (i : X w) : |select f x i|≤|x i| := by
  cases f with | none=>rfl | some j=>by_cases z:i j=0 <;> simp [select,testBit,z]

theorem insert_prefix {I : Type*} [Fintype I] (key : I→X n) (val : I→ℤ) (m : Trie.Tree n)
    (xs : List I) (un : xs.Nodup) (bound : I→ℤ) (positive_ : ∀i,0≤bound i) (major : ∀i,|val i|≤bound i) (j : X n) :
    |read n (insertAll key val m xs) j|≤|read n m j|+∑i,bound i := by
  rw [read_many,←List.sum_toFinset _ un]
  apply (abs_add_le ..).trans
  apply add_le_add_left
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (g:=bound) ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>positive_ i))
  intro i _;by_cases e:key i=j <;> simp [e,major,positive_]

theorem compression_partial (h : X w→X b) (f : Option (Fin w)) (m : Trie.Tree w) (xs : List (X w))
    (un : xs.Nodup) (j : X b) :
    |read b (insertAll h (select f (read w m)) .empty xs) j|≤l1 (read w m) := by
  have t:=insert_prefix h (select f (read w m)) .empty xs un (fun i=>|read w m i|)
    (fun i=>abs_nonneg _) (selected_abs f _) j
  rwa [read_empty,abs_zero,zero_add] at t

theorem addition_partial (h : X w→X b) (r : X w→ℤ) (guess_ : X b→X w) (m : Trie.Tree w)
    (xs : List (X b)) (un : xs.Nodup) (j : X w) :
    |read w (insertAll guess_ (fun i=>if h (guess_ i)=i then binsum h r i else 0) m xs) j|≤
    l1 (read w m)+l1 r := by
  have abs_ (i:X b) : |if h (guess_ i)=i then binsum h r i else 0|≤localMass h r i := by
    by_cases z:h (guess_ i)=i <;> simp [z,sum_bound,local_nonneg]
  have t:=insert_prefix guess_ _ m xs un _ (local_nonneg h r) abs_ j
  rw [all_mass] at t;exact t.trans (add_le_add_right (point_mass _ _) _)

theorem score_partial (h : Fin q→X w→X b) (r : X w→ℤ) (S : Finset (Fin q×X b)) :
    ∑p∈S,|binsum (h p.1) r p.2|≤(q:ℤ)*l1 r := by
  have a:=part_le S (sketch h r)
  exact a.trans (by simpa only [Fintype.card_fin] using upper h r)

theorem stage_bounds (t s : ℕ) (tp : 0<t) (sp : 0<s) (C : X w→Bool) (cap : (SparseWalshCI.support C).card≤s) (round_ : ℕ) :
    let k:=min s (2^w)
    let h:=fun j i=>maps (parameterMatrices t 128 w k) j i
    let x:=walsh C
    let y:=read w (iterate (observed h x) h k ⟨0,Nat.two_pow_pos _⟩ round_)
    let M:=(2:ℤ)^(w+w)
    dist x y≤M ∧ l1 y≤2*M ∧ ∀j,
      let z:=proposal h k (addresses (Parameters.m t 128 w k*Parameters.d t 128 w)) x y j
      l1 z≤3*M ∧ dist x z≤4*M ∧ proposedScore h k (addresses _) x y j≤4*(Parameters.q t 128 w:ℤ)*M := by
  let k:=min s (2^w)
  let h:=fun j i=>maps (parameterMatrices t 128 w k) j i
  let x:=walsh C
  let y:=read w (iterate (observed h x) h k ⟨0,Nat.two_pow_pos _⟩ round_)
  let M:=(2:ℤ)^(w+w)
  have s_:(Decoding.support x).card≤k := le_min cap ((card_le_univ _).trans_eq (card_cube _))
  obtain ⟨loss_,ld,expands⟩:=public_expansion t 128 w k tp (lt_min sp (Nat.two_pow_pos _)) (min_le_right ..)
  have X:l1 x≤M:=bounded_norm x w (walsh_bound C)
  have e:dist x y≤l1 x:=sparse_residual _ h k loss_ ld expands x s_ round_
  have Y:=approximant_norm x y
  have yy:l1 y≤2*M:=by omega
  refine ⟨e.trans X,yy,?_⟩;intro j
  obtain ⟨_,Z,cost⟩:=scored_width h _ x k loss_ ld expands s_ round_ j (addresses _)
  change l1 (proposal h k (addresses _) x y j)≤3*l1 x at Z
  have delta:=sub_norm x (proposal h k (addresses _) x y j)
  have zz:=Z.trans (mul_le_mul_of_nonneg_left X (by decide : (0:ℤ)≤3))
  have rr:=delta.trans (add_le_add X zz)
  exact ⟨zz,rr.trans_eq (by ring),cost.trans (mul_le_mul_of_nonneg_left X (by positivity))⟩

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.stage_bounds
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.addition_partial
