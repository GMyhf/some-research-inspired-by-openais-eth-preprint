import Paper7.NormalBarrierSparseWalshCIBinMass

/-! The signed bins obey the restricted l1 estimate. Expansion also
supplies one seed at which the sum of all off-maximum masses is small.
The proof uses the actual signed bins of the same map as the decoder. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open Finset Collisions Condenser
open scoped Classical BigOperators
variable {I D B : Type*} [Fintype I] [Fintype D] [Fintype B]

def main (h : D→I→B) (S : Finset I) (x : I→ℤ) (p : D×B) : ℤ := peak h S (fun i=>(x i).natAbs) p
def noise (h : D→I→B) (S : Finset I) (x : I→ℤ) (p : D×B) :=
  localMass (h p.1) x p.2 - main h S x p

theorem partition (x : I→ℤ) (S : Finset I) : part S x+part Sᶜ x=l1 x :=
  Finset.sum_add_sum_compl S _

omit [Fintype I] in
theorem peaks (h : D→I→B) (k A : ℕ)
    (expands : ∀S:Finset I,S.card≤k → A*S.card≤(visited h S).card)
    (S : Finset I) (cap : S.card≤k) (x : I→ℤ) :
    (A:ℤ)*part S x≤∑p:D×B,main h S x p := by
  have natBound := total_peaks h k A expands S cap (fun i=>(x i).natAbs)
  have conv : (A:ℤ)*(mass_ S (fun i=>(x i).natAbs):ℕ)≤(mass_ univ (peak h S (fun i=>(x i).natAbs)):ℕ) := by exact_mod_cast natBound
  simpa only [part,main,mass_,Nat.cast_sum,Int.natCast_natAbs] using conv

theorem lower (h : D→I→B) (k A : ℕ)
    (expands : ∀S:Finset I,S.card≤k → A*S.card≤(visited h S).card)
    (S : Finset I) (cap : S.card≤k) (x : I→ℤ) :
    2*((A:ℤ)*part S x)≤l1 (sketch h x)+(Fintype.card D:ℤ)*l1 x := by
  have dom:=peaks h k A expands S cap x
  have point := Finset.sum_le_sum (s:=univ) (fun p _=>peak_bound h S x p)
  change (∑p,2*main h S x p)≤(∑p:D×B,(|sketch h x p|+localMass (h p.1) x p.2)) at point
  rw [←Finset.mul_sum,sum_add_distrib,all_pairs] at point
  exact (mul_le_mul_of_nonneg_left dom (by decide : (0:ℤ)≤2)).trans point

theorem good_seed [Nonempty D] (h : D→I→B) (k A : ℕ)
    (expands : ∀S:Finset I,S.card≤k → A*S.card≤(visited h S).card)
    (S : Finset I) (cap : S.card≤k) (x : I→ℤ) :
    ∃t:D,(Fintype.card D:ℤ)*(∑b,noise h S x (t,b))≤
      (Fintype.card D:ℤ)*l1 x-(A:ℤ)*part S x := by
  have sum_:=peaks h k A expands S cap x
  rw [Fintype.sum_prod_type] at sum_
  have all_ : (∑_:D,(A:ℤ)*part S x)≤∑t:D,(Fintype.card D:ℤ)*(∑b:B,main h S x (t,b)) := by
    rw [sum_const,card_univ,nsmul_eq_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left sum_ (by positivity)
  obtain ⟨t,_,dominates⟩:=exists_le_of_sum_le univ_nonempty all_
  refine ⟨t,?_⟩
  simp only [noise,sum_sub_distrib,all_mass,mul_sub]
  omega

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.lower
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.good_seed
