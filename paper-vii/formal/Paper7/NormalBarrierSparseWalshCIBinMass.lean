import Paper7.NormalBarrierSparseWalshCICollisionMass

/-! Signed bin sums, additivity and the pointwise estimate for the
largest coefficient in a bucket. All quantities are finite integer
sums and the residual vector may have arbitrary signs. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open Finset Collisions
open scoped BigOperators Classical
variable {I D B : Type*} [Fintype I] [Fintype D] [Fintype B]

def l1 (x : I→ℤ) := ∑i,|x i|
def part (S : Finset I) (x : I→ℤ) := ∑i∈S,|x i|
def binsum (h : I→B) (x : I→ℤ) (b : B) := ∑i,if h i=b then x i else 0
def localMass (h : I→B) (x : I→ℤ) (b : B) := binsum h (fun i=>|x i|) b
def sketch (h : D→I→B) (x : I→ℤ) (p : D×B) := binsum (h p.1) x p.2

omit [Fintype B] in
theorem local_nonneg (h : I→B) (x : I→ℤ) (b : B) : 0≤localMass h x b :=
  sum_nonneg (fun i _=>by dsimp;split <;> positivity)

theorem all_bins (h : I→B) (x : I→ℤ) : ∑b,binsum h x b=∑i,x i := by
  unfold binsum;rw [sum_comm];simp

theorem all_mass (h : I→B) (x : I→ℤ) : ∑b,localMass h x b=l1 x := all_bins _ _

theorem all_pairs (h : D→I→B) (x : I→ℤ) :
    (∑p:D×B,localMass (h p.1) x p.2)=(Fintype.card D:ℤ)*l1 x := by
  rw [Fintype.sum_prod_type];simp only [all_mass,sum_const,card_univ,nsmul_eq_mul]

omit [Fintype B] in
theorem sum_bound (h : I→B) (x : I→ℤ) (b : B) : |binsum h x b|≤localMass h x b := by
  unfold binsum localMass
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply sum_congr rfl;intro i _
  by_cases e:h i=b <;> simp [e]

theorem upper (h : D→I→B) (x : I→ℤ) : l1 (sketch h x)≤(Fintype.card D:ℤ)*l1 x := by
  rw [←all_pairs h x];apply sum_le_sum
  exact fun p _=>sum_bound _ _ _

omit [Fintype B] in
theorem local_gap (h : I→B) (x : I→ℤ) (i : I) :
    |binsum h x (h i)-x i|≤localMass h x (h i)-|x i| := by
  let b:=h i
  let vals : I→ℤ:=fun j=>if h j=b then x j else 0
  have one : vals i=x i := if_pos rfl
  have reform : (∑j∈univ.erase i,vals j)+x i=binsum h x b := by
    rw [←one];exact sum_erase_add _ _ (mem_univ i)
  have norms : (∑j∈univ.erase i,|vals j|)+|x i|=localMass h x b := by
    rw [←one,sum_erase_add _ _ (mem_univ i)]
    unfold localMass binsum
    apply sum_congr rfl;intro j _;by_cases e:h j=b <;> simp [vals,e]
  have bd:=Finset.abs_sum_le_sum_abs vals (univ.erase i)
  change |binsum h x b-x i|≤localMass h x b-|x i|
  rw [←reform,add_sub_cancel_right,←norms,add_sub_cancel_right];exact bd

omit [Fintype B] in
theorem leading (h : I→B) (x : I→ℤ) (i : I) :
    2*|x i|≤|binsum h x (h i)|+localMass h x (h i) := by
  have gap:=local_gap h x i
  have tri:=abs_sub_le (x i) (binsum h x (h i)) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at tri
  omega

omit [Fintype D] [Fintype B] in
theorem peak_bound (h : D→I→B) (S : Finset I) (x : I→ℤ) (p : D×B) :
    2*(peak h S (fun i=>(x i).natAbs) p:ℤ)≤|sketch h x p|+localMass (h p.1) x p.2 := by
  let f:=fun i=>(x i).natAbs
  by_cases z:peak h S f p=0
  · change 2*(peak h S f p:ℤ)≤_
    rw [z,Nat.cast_zero,mul_zero];exact add_nonneg (abs_nonneg _) (local_nonneg ..)
  · have pos : 0<peak h S f p:=Nat.pos_of_ne_zero z
    have lt : peak h S f p-1<peak h S f p:=by omega
    obtain ⟨i,hi,hit⟩:=Finset.lt_sup_iff.mp lt
    by_cases e:h p.1 i=p.2
    · rw [if_pos e] at hit
      have max_ : f i≤peak h S f p := by
        have bound := Finset.le_sup (f:=fun i=>if h p.1 i=p.2 then f i else 0) hi
        change (if h p.1 i=p.2 then f i else 0)≤peak h S f p at bound
        rwa [if_pos e] at bound
      have same : peak h S f p=f i := by omega
      change 2*(peak h S f p:ℤ)≤_
      rw [same,show (f i:ℤ)=|x i| from Int.natCast_natAbs _]
      simpa only [e,sketch] using leading (h p.1) x i
    · rw [if_neg e] at hit;omega

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.peak_bound
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.upper
