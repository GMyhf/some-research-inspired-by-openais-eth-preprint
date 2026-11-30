import Paper7.NormalBarrierSparseWalshCIIterations

/-! Termination after a public number of steps for sparse integer
spectra. The exact iterate is evaluated from the original Boolean
circuit's measurement files and its explicit sparse trie is returned. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoder
open QuadraticVerifier Decoding Trie Storage Condenser Finset
open scoped BigOperators Classical
local instance (priority := 10000) exactWordsEq {n : ℕ} : DecidableEq (X n) := Classical.decEq _

theorem bounded_norm (x : X w→ℤ) (L : ℕ) (cap : ∀i,|x i|≤(2:ℤ)^L) : l1 x≤(2:ℤ)^(w+L) := by
  calc
    _≤∑_i:X w,(2:ℤ)^L:=sum_le_sum (fun i _=>cap i)
    _=_:=by simp [pow_add]

theorem tail_zero (x : X w→ℤ) : part (Decoding.support x)ᶜ x=0 := by
  apply sum_eq_zero;intro i hi
  have z:x i=0:=by simpa [Decoding.support] using hi
  simp [z]

theorem dist_zero {I : Type*} [Fintype I] (x y : I→ℤ) (z : Decoding.dist x y≤0) : y=x := by
  funext i
  have h:=single_le_sum (s:=univ) (f:=fun j=>|x j-y j|) (fun j _=>abs_nonneg _) (mem_univ i)
  have eq:=abs_eq_zero.mp (le_antisymm (h.trans z) (abs_nonneg _))
  exact (sub_eq_zero.mp eq).symm

theorem sparse (base : Fin d) (h : Fin d→X w→X b) (k loss : ℕ) (ld : 128*loss≤d)
    (expands : ∀S:Finset (X w),S.card≤4*k → (d-loss)*S.card≤(visited h S).card)
    (x : X w→ℤ) (L : ℕ) (cap : ∀i,|x i|≤(2:ℤ)^L) (sp : (Decoding.support x).card≤k) :
    read w (iterate (observed h x) h k base (w+L+1))=x := by
  have bound:=iterate_bound base h k loss ld expands x (Decoding.support x) sp (w+L+1)
  rw [tail_zero,mul_zero,mul_zero,add_zero,pow_succ] at bound
  apply dist_zero
  by_contra positive_
  have one : 1≤Decoding.dist x (read w (iterate (observed h x) h k base (w+L+1))) := by omega
  have high:=mul_le_mul_of_nonneg_left one (by positivity : 0≤(2:ℤ)^(w+L)*2)
  rw [mul_one] at high
  have cap_:=bounded_norm x L cap
  have pos:0<(2:ℤ)^(w+L):=by positivity
  omega

def recover (C : X w→Bool) (H : Fin d→(X w→ₗ[F]X b)) (k : ℕ) (base : Fin d) :=
  iterate (initial (files C H)) (fun t i=>H t i) k base (w+w+1)

theorem recover_exact (base : Fin d) (H : Fin d→(X w→ₗ[F]X b)) (k loss : ℕ) (ld : 128*loss≤d)
    (expands : ∀S:Finset (X w),S.card≤4*k → (d-loss)*S.card≤(visited (fun t i=>H t i) S).card)
    (C : X w→Bool) (sp : (SparseWalshCI.support C).card≤k) :
    read w (recover C H k base)=walsh C ∧ (keys (recover C H k base)).length≤k := by
  constructor
  · unfold recover;rw [read_files]
    exact sparse base _ k loss ld expands _ w (walsh_bound C) sp
  · exact iterate_size ..

end Paper7.NormalBarrier.SparseWalshCI.Decoder
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoder.sparse
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoder.recover_exact
