import Paper7.NormalBarrierSparseWalshCIPackets
import Paper7.NormalBarrierSparseWalshCIStorage
import Paper7.NormalBarrierSparseWalshCIContraction

/-! An entire iteration on sparse frequency tries and a fixed bank of
measurements. The source signal is absent from the iteration's input. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Decoder
open QuadraticVerifier Decoding Trie Storage Finset
open scoped BigOperators

def packed (h : Fin d→X w→X b) (m : Trie.Tree w) : Store d w (Trie.Tree b) :=
  fill (recorded h m)
def load_ (p : Store d w (Trie.Tree b)) : Data (Fin d) (X b) w := fun t f=>read b (access p t f)

theorem packed_exact (h : Fin d→X w→X b) (m : Trie.Tree w) : load_ (packed h m)=observed h (read w m) := by
  funext t f j;rw [load_,packed,stored];exact compressed_exact ..

def chosenBins (A : Data (Fin d) (X b) w) (t : Fin d) (k : ℕ) :=
  (Largest.sorted (fun j=>(A t none j).natAbs) (addresses b)).take (2*k)

def candidate (h : Fin d→X w→X b) (A : Data (Fin d) (X b) w) (t : Fin d) (k : ℕ) (m : Trie.Tree w) :=
  let c:=readGuess A t
  let inputs:=chosenBins A t k
  insertAll c (fun j=>if h t (c j)=j then A t none j else 0) m inputs

theorem candidate_read (h : Fin d→X w→X b) (A : Data (Fin d) (X b) w) (t : Fin d) (k : ℕ) (m : Trie.Tree w) (i : X w) :
    read w (candidate h A t k m) i=read w m i+readUpdate h A t (addresses b) (2*k) i := by
  let c:=readGuess A t
  let xs:=chosenBins A t k
  have uniq:xs.Nodup := (List.take_sublist _ _).nodup ((Largest.perm _ _).nodup_iff.mpr (address_unique b))
  rw [candidate,read_many,←List.sum_toFinset _ uniq]
  congr 1
  trans ∑j∈xs.toFinset,if j=h t i then (if c (h t i)=i then A t none (h t i) else 0) else 0
  · apply sum_congr rfl;intro j _
    change (if c j=i then (if h t (c j)=j then A t none j else 0) else 0)=_
    by_cases e:j=h t i
    · subst j;by_cases a:c (h t i)=i <;> simp [a]
    · by_cases a:c j=i
      · simp [a,e,Ne.symm e]
      · simp [a,e]
  · unfold readUpdate put readTop Largest.top
    by_cases e:h t i∈xs <;> by_cases s:c (h t i)=i <;> simp [xs,chosenBins,c] at e s ⊢ <;> simp_all

def residual (A : Data (Fin d) (X b) w) (h : Fin d→X w→X b) (m : Trie.Tree w) :=
  bankSub A (load_ (packed h m))

theorem actual_residual (h : Fin d→X w→X b) (x : X w→ℤ) (m : Trie.Tree w) :
    residual (observed h x) h m=observed h (fun i=>x i-read w m i) := by
  rw [residual,packed_exact,observed_sub]

def round (A : Data (Fin d) (X b) w) (h : Fin d→X w→X b) (k : ℕ) (base : Fin d) (m : Trie.Tree w) :=
  let R:=residual A h m
  let make:=fun t=>candidate h R t k m
  let evaluate:=fun t=>scoreRead (residual A h (make t))
  prune (make (minimum evaluate base (seeds d))) k

theorem round_size (A : Data (Fin d) (X b) w) (h : Fin d→X w→X b) (k : ℕ) (base : Fin d) (m : Trie.Tree w) :
    (keys (round A h k base m)).length≤k := prune_length ..

theorem trial_read (h : Fin d→X w→X b) (x : X w→ℤ) (t : Fin d) (k : ℕ) (m : Trie.Tree w) :
    read w (candidate h (residual (observed h x) h m) t k m)=proposal h k (addresses b) x (read w m) t := by
  funext i
  rw [candidate_read,actual_residual,read_update]
  rfl

end Paper7.NormalBarrier.SparseWalshCI.Decoder
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoder.trial_read
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoder.round_size
