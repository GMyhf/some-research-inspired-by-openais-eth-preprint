import Paper7.NormalBarrierSparseWalshCITrie
import Paper7.NormalBarrierSparseWalshCIObservations

/-! Fill one compressed bucket trie by a single pass over the current
frequency records. Each record is visited once for a given seed and
flag, independently of the number of compressed addresses. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Trie
open QuadraticVerifier Decoding Finset
open scoped BigOperators

def insertAll {I : Type*} (key : I→X n) (value : I→ℤ) (m : Tree n) : List I→Tree n
  | []=>m
  | p::xs=>add n (insertAll key value m xs) (key p) (value p)

theorem read_many {I : Type*} (key : I→X n) (value : I→ℤ) (m : Tree n) (xs : List I) (j : X n) :
    read n (insertAll key value m xs) j=read n m j+(xs.map (fun p=>if key p=j then value p else 0)).sum := by
  induction xs with
  | nil=>simp [insertAll]
  | cons p xs ih=>simp only [insertAll,read_add,ih,List.map_cons,List.sum_cons];omega

theorem length_many {I : Type*} (key : I→X n) (value : I→ℤ) (m : Tree n) (xs : List I) :
    (keys (insertAll key value m xs)).length≤(keys m).length+xs.length := by
  induction xs with
  | nil=>simp [insertAll]
  | cons p xs ih=>
    have h:=key_add (insertAll key value m xs) (key p) (value p)
    change (keys (add n (insertAll key value m xs) (key p) (value p))).length≤_
    rw [List.length_cons];omega

def compressed (h : X w→X b) (f : Option (Fin w)) (m : Tree w) : Tree b :=
  insertAll h (select f (read w m)) .empty (keys m)

theorem compressed_exact (h : X w→X b) (f : Option (Fin w)) (m : Tree w) (j : X b) :
    read b (compressed h f m) j=binsum h (select f (read w m)) j := by
  rw [compressed,read_many,read_empty,zero_add,←List.sum_toFinset _ (nodup m)]
  unfold binsum
  trans ∑p,if h p=j then select f (read w m) p else 0
  swap
  · apply sum_congr rfl;intro i _;by_cases e:h i=j <;> simp [e]
  apply sum_subset (subset_univ _)
  intro i _ absent
  have zero : read w m i=0 := by
    by_contra ne
    exact absent (List.mem_toFinset.mpr (represented m i ne))
  by_cases e:h i=j
  · rw [if_pos e];cases f with
    | none=>exact zero
    | some k=>by_cases t:i k=0 <;> simp [select,testBit,t,zero]
  · exact if_neg e

def recorded {D : Type*} (h : D→X w→X b) (m : Tree w) (t : D) (f : Option (Fin w)) :=
  compressed (h t) f m

theorem observed_records {D : Type*} (h : D→X w→X b) (m : Tree w) :
    (fun t f=>read b (recorded h m t f))=observed h (read w m) := by
  funext t f j;exact compressed_exact .. 

def prune (m : Tree w) (k : ℕ) :=
  let keep_:=((Largest.sorted (fun i=>(read w m i).natAbs) (keys m)).take k)
  insertAll id (read w m) .empty keep_

theorem prune_exact (m : Tree w) (k : ℕ) :
    read w (prune m k)=keep (Largest.top (fun i=>(read w m i).natAbs) (keys m) k) (read w m) := by
  funext i
  let xs:=((Largest.sorted (fun i=>(read w m i).natAbs) (keys m)).take k)
  have unique : xs.Nodup :=
    (List.take_sublist _ _).nodup ((Largest.perm _ _).nodup_iff.mpr (nodup m))
  change read w (insertAll id (read w m) .empty xs) i=_
  rw [read_many,read_empty,zero_add,←List.sum_toFinset _ unique]
  simp [keep,Largest.top,xs]

theorem prune_length (m : Tree w) (k : ℕ) : (keys (prune m k)).length≤k := by
  unfold prune
  refine (length_many ..).trans ?_
  simp [keys]

end Paper7.NormalBarrier.SparseWalshCI.Trie
#print axioms Paper7.NormalBarrier.SparseWalshCI.Trie.observed_records
#print axioms Paper7.NormalBarrier.SparseWalshCI.Trie.prune_exact
