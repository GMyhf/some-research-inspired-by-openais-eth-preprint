import Paper7.NormalBarrierSparseWalshCIBinMass
import Paper7.NormalBarrierSparseWalshCIBuckets

/-! CI's deterministic magnitude comparison recovers every bit of a
sufficiently dominant frequency in its bin. All comparisons here use
the measured signed bucket sums and their bit-selected companions. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open QuadraticVerifier Finset
open scoped BigOperators Classical
variable {I B : Type*} [Fintype I]

def away (h : I→B) (x : I→ℤ) (i : I) := ∑j∈univ.erase i,if h j=h i then |x j| else 0

theorem rest_mass (h : I→B) (x : I→ℤ) (i : I) : away h x i+|x i|=localMass h x (h i) := by
  have e:=Finset.sum_erase_add (f:=fun j=>if h j=h i then |x j| else 0) univ (mem_univ i)
  simpa only [if_pos rfl] using e

theorem mask_gap (h : I→B) (x : I→ℤ) (mask : I→Bool) (i : I) :
    let y:=fun j=>if mask j then x j else 0
    |binsum h y (h i)-y i|≤away h x i := by
  let y:=fun j=>if mask j then x j else 0
  have point : away h y i≤away h x i := by
    apply sum_le_sum;intro j _
    by_cases z:h j=h i <;> cases eq:mask j <;> simp [y,z,eq]
  have first:=local_gap h y i
  have r:=rest_mass h y i
  exact first.trans (by omega)

theorem amplitude (u v N : ℤ) (diff : |u-v|≤N) : |v|-N≤|u| ∧ |u|≤|v|+N := by
  have t:=abs_sub_le u v 0
  have s:=abs_sub_le v u 0
  rw [sub_zero,sub_zero] at t s
  rw [abs_sub_comm v u] at s
  omega

def search (whole : ℤ) (selected : Fin w→ℤ) : X w := fun j=>
  if |whole|≤2*|selected j| then 1 else 0
def guess (h : X w→B) (x : X w→ℤ) (b : B) :=
  search (binsum h x b) (fun j=>binsum h (testBit j x) b)

theorem searched (h : X w→B) (x : X w→ℤ) (v : X w) (heavy : 3*away h x v< |x v|) :
    guess h x (h v)=v := by
  have total:=local_gap h x v
  have rest:=rest_mass h x v
  have base := amplitude _ _ (away h x v) (total.trans (by omega))
  funext i
  let f:=fun j:X w=>decide (j i≠0)
  have pieces:=mask_gap h x f v
  have words : (fun j=>if f j then x j else 0)=testBit i x := by
    funext j;by_cases z:j i=0 <;> simp [f,testBit,z]
  change |binsum h (fun j=>if f j then x j else 0) (h v)-(if f v then x v else 0)|≤away h x v at pieces
  rw [words] at pieces
  rcases field_zero_or_one (v i) with z | o
  · have no : f v=false:=by simp [f,z]
    rw [no] at pieces;simp only [Bool.false_eq_true,if_false,sub_zero] at pieces
    simp only [guess,search,z]
    rw [if_neg (by omega)]
  · have yes : f v=true:=by simp [f,o]
    rw [yes] at pieces;simp only [if_true] at pieces
    have sel:=amplitude _ _ _ pieces
    simp only [guess,search,o]
    rw [if_pos (by omega)]

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.searched
