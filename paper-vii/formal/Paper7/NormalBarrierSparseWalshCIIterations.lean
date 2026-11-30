import Paper7.NormalBarrierSparseWalshCIDecoder

/-! The measured decoder starts with the empty trie and iterates a
fixed number of times. Its tail guarantee and exact sparse recovery
refer to the very same deterministic iterate. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoder
open QuadraticVerifier Decoding Trie Storage Finset Condenser
open scoped BigOperators Classical
local instance (priority := 10000) iterateWordsEq {n : ℕ} : DecidableEq (X n) := Classical.decEq _

theorem within (m : Trie.Tree w) : Decoding.support (read w m)⊆(keys m).toFinset := by
  intro i hi;exact List.mem_toFinset.mpr (represented m i (mem_filter.mp hi).2)

theorem cardinal (m : Trie.Tree w) : (Decoding.support (read w m)).card≤(keys m).length :=
  (card_le_card (within m)).trans_eq (List.toFinset_card_of_nodup (nodup m))

theorem exact_prune (m : Trie.Tree w) (k : ℕ) : read w (prune m k)=pruned k (keys m) (read w m) := by
  rw [prune_exact];funext i;simp [pruned,keep,Largest.top]

theorem step_contract (base : Fin d) (h : Fin d→X w→X b) (k loss : ℕ) (ld : 128*loss≤d)
    (expands : ∀S:Finset (X w),S.card≤4*k → (d-loss)*S.card≤(visited h S).card)
    (x : X w→ℤ) (m : Trie.Tree w) (mc : (keys m).length≤k) (U : Finset (X w)) (uc : U.card≤k) :
    2*Decoding.dist x (read w (round (observed h x) h k base m))≤Decoding.dist x (read w m)+90*part Uᶜ x := by
  letI : Nonempty (Fin d):=⟨base⟩
  let A:=observed h x
  let y:=read w m
  let make:=fun t=>candidate h (residual A h m) t k m
  let val:=fun t=>scoreRead (residual A h (make t))
  let t:=minimum val base (seeds d)
  have same (j : Fin d) : read w (make j)=proposal h k (addresses b) x y j:=trial_read .. 
  have eqval (j : Fin d) : val j=proposedScore h k (addresses b) x y j := by
    change scoreRead (residual (observed h x) h (make j))=_
    rw [actual_residual,score_exact,observed_score,same];rfl
  have wins (j : Fin d) : proposedScore h k (addresses b) x y t≤proposedScore h k (addresses b) x y j := by
    rw [←eqval,←eqval];exact (min_spec val base (seeds d)).2 j (seed_full j)
  have repr_:=within (make t)
  rw [same] at repr_
  have out_:=contraction h k loss (by simpa using ld) (by simpa using expands) (addresses b)
    (address_unique b) (by ext i;simp [addresses,(QuotientRecovery.numbered b).surjective i]) x y ((cardinal m).trans mc) U uc t wins (keys (make t)) (nodup _) repr_
  change 2*Decoding.dist x (read w (prune (make t) k))≤_
  rw [exact_prune,same];exact out_

def iterate (A : Data (Fin d) (X b) w) (h : Fin d→X w→X b) (k : ℕ) (base : Fin d) : ℕ→Trie.Tree w
  | 0=>.empty
  | n+1=>round A h k base (iterate A h k base n)

theorem iterate_size (A : Data (Fin d) (X b) w) (h : Fin d→X w→X b) (k : ℕ) (base : Fin d) (n : ℕ) :
    (keys (iterate A h k base n)).length≤k := by
  cases n with | zero=>simp [iterate,keys] | succ n=>exact round_size ..

theorem iterate_bound (base : Fin d) (h : Fin d→X w→X b) (k loss : ℕ) (ld : 128*loss≤d)
    (expands : ∀S:Finset (X w),S.card≤4*k → (d-loss)*S.card≤(visited h S).card)
    (x : X w→ℤ) (U : Finset (X w)) (uc : U.card≤k) (n : ℕ) :
    (2:ℤ)^n*Decoding.dist x (read w (iterate (observed h x) h k base n)) ≤
      l1 x+((2:ℤ)^n-1)*(90*part Uᶜ x) := by
  induction n with
  | zero=>
    simp only [iterate,pow_zero,one_mul,sub_self,zero_mul,add_zero]
    unfold Decoding.dist l1;simp [read_empty]
  | succ n ih=>
    let m:=iterate (observed h x) h k base n
    have step_:=step_contract base h k loss ld expands x m (iterate_size ..) U uc
    have mult:=mul_le_mul_of_nonneg_left step_ (by positivity : (0:ℤ)≤2^n)
    change (2:ℤ)^(n+1)*Decoding.dist x (read w (round (observed h x) h k base m))≤_
    change (2:ℤ)^n*Decoding.dist x (read w m)≤_ at ih
    rw [pow_succ];nlinarith only [mult,ih]

end Paper7.NormalBarrier.SparseWalshCI.Decoder
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoder.step_contract
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoder.iterate_bound
