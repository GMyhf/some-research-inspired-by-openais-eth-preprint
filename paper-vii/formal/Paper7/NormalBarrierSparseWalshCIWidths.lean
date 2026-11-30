import Paper7.NormalBarrierSparseWalshCIExact

/-! Value widths in the exact-sparse execution. Every prefix of a
signed bucket sum is bounded by the sum of magnitudes. The update's
own magnitude is bounded without assuming that its seed wins. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open QuadraticVerifier Finset Condenser Decoder Trie
open scoped BigOperators Classical
local instance (priority := 10000) widthWordsEq {n : ℕ} : DecidableEq (X n) := Classical.decEq _
variable {I : Type*} [Fintype I]

theorem l1_add (x y : I→ℤ) : l1 (fun i=>x i+y i)≤l1 x+l1 y := by
  unfold l1;rw [←sum_add_distrib];exact sum_le_sum (fun i _=>abs_add_le ..)

theorem approximant_norm (x y : I→ℤ) : l1 y≤l1 x+dist x y := by
  have tri (i : I) : |y i|≤|x i|+|x i-y i| := by
    have t:=abs_sub_le (y i) (x i) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at t;omega
  have bound:=sum_le_sum (s:=univ) (fun i _=>tri i)
  rw [sum_add_distrib] at bound;exact bound

theorem update_norm {B : Type*} [Fintype B] (h : X w→B) (r : X w→ℤ) (T : Finset B) :
    l1 (estimate h T r)≤l1 r := by
  rw [←all_mass h (estimate h T r),←all_mass h r]
  exact sum_le_sum (fun b _=>(put_bound h T (binsum h r) (guess h r) b).trans (sum_bound h r b))

theorem trial_norm {D B : Type*} [Fintype B] (h : D→X w→B) (x y : X w→ℤ) (k : ℕ) (xs : List B) (t : D) :
    l1 (proposal h k xs x y t)≤l1 x+2*dist x y := by
  let r:=fun i=>x i-y i
  let T:=retained (h t) r xs (2*k)
  have a:=approximant_norm x y
  have b:=update_norm (h t) r T
  have c:=l1_add y (estimate (h t) T r)
  change l1 (proposal h k xs x y t)≤l1 y+l1 (estimate (h t) T r) at c
  change l1 (estimate (h t) T r)≤dist x y at b
  omega

theorem sub_norm (x y : I→ℤ) : dist x y≤l1 x+l1 y := by
  unfold dist l1;rw [←sum_add_distrib]
  exact sum_le_sum (fun i _=>abs_sub ..)

theorem prefix_abs (x : I→ℤ) (S : Finset I) : |∑i∈S,x i|≤l1 x :=
  (Finset.abs_sum_le_sum_abs ..).trans (part_le S x)

theorem sparse_residual (base : Fin d) (h : Fin d→X w→X b) (k loss : ℕ) (ld : 128*loss≤d)
    (expands : ∀S:Finset (X w),S.card≤4*k → (d-loss)*S.card≤(visited h S).card)
    (x : X w→ℤ) (sp : (support x).card≤k) (n : ℕ) :
    dist x (read w (iterate (observed h x) h k base n))≤l1 x := by
  have all_:=iterate_bound base h k loss ld expands x (support x) sp n
  rw [tail_zero,mul_zero,mul_zero,add_zero] at all_
  refine (le_mul_of_one_le_left (part_nonneg univ _) ?_).trans all_
  exact one_le_pow₀ (by decide)

theorem scored_width (h : Fin d→X w→X b) (base : Fin d) (x : X w→ℤ) (k loss : ℕ)
    (ld : 128*loss≤d) (expands : ∀S:Finset (X w),S.card≤4*k → (d-loss)*S.card≤(visited h S).card)
    (sp : (support x).card≤k) (n : ℕ) (t : Fin d) (xs : List (X b)) :
    let y:=read w (iterate (observed h x) h k base n)
    let z:=proposal h k xs x y t
    l1 y≤2*l1 x ∧ l1 z≤3*l1 x ∧ proposedScore h k xs x y t≤4*(d:ℤ)*l1 x := by
  let y:=read w (iterate (observed h x) h k base n)
  let z:=proposal h k xs x y t
  have e:=sparse_residual base h k loss ld expands x sp n
  change dist x y≤l1 x at e
  have ny:=approximant_norm x y
  have nz:=trial_norm h x y k xs t
  change l1 z≤l1 x+2*dist x y at nz
  have se:=sub_norm x z
  have u:=upper h (fun i=>x i-z i)
  rw [Fintype.card_fin] at u
  change proposedScore h k xs x y t≤(d:ℤ)*dist x z at u
  have part_:=mul_le_mul_of_nonneg_left (show dist x z≤4*l1 x by omega) (by positivity : (0:ℤ)≤d)
  change l1 y≤2*l1 x ∧ l1 z≤3*l1 x ∧ proposedScore h k xs x y t≤4*(d:ℤ)*l1 x
  exact ⟨by omega,by omega,u.trans (by nlinarith only [part_])⟩

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.scored_width
