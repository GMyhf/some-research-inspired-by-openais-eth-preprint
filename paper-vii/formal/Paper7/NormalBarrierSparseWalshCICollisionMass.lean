import Paper7.NormalBarrierSparseWalshCICondenserNeighbors

/-! Layer counting gives the weighted collision inequality of CI
Lemma 25 directly for integer amplitudes, including arbitrary ties. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Collisions
open Finset Condenser
open scoped BigOperators Classical
variable {I D B : Type*} [Fintype D] [Fintype B]

def mass_ (S : Finset I) (f : I→ℕ) := ∑i∈S,f i
def level_ (S : Finset I) (f : I→ℕ) (j : ℕ) := S.filter (fun i=>j<f i)
def peak (h : D→I→B) (S : Finset I) (f : I→ℕ) (p : D×B) :=
  S.sup (fun i=>if h p.1 i=p.2 then f i else 0)

theorem layers (S : Finset I) (f : I→ℕ) (M : ℕ) (fits : ∀i∈S,f i≤M) :
    mass_ S f=∑j∈range M,(level_ S f j).card := by
  have per (i) (hi:i∈S) : ∑j∈range M,(if j<f i then 1 else 0)=f i := by
    rw [←card_filter]
    have subset : (range M).filter (fun j=>j<f i)=range (f i) := by
      ext j;simp only [mem_filter,mem_range]
      exact ⟨And.right,fun h=>⟨h.trans_le (fits i hi),h⟩⟩
    rw [subset,card_range]
  calc
    _=∑i∈S,∑j∈range M,(if j<f i then 1 else 0) := sum_congr rfl (fun i hi=>(per i hi).symm)
    _=_ := by rw [sum_comm];simp only [level_,card_filter]

theorem peak_level (h : D→I→B) (S : Finset I) (f : I→ℕ) (j : ℕ) :
    level_ univ (peak h S f) j=visited h (level_ S f j) := by
  ext p
  simp only [level_,mem_filter,mem_univ,true_and,peak,Finset.lt_sup_iff,visited,mem_image,mem_product]
  constructor
  · rintro ⟨x,hx,px⟩
    by_cases b:h p.1 x=p.2
    · rw [if_pos b] at px;exact ⟨(x,p.1),⟨⟨hx,px⟩,trivial⟩,Prod.ext rfl b⟩
    · rw [if_neg b] at px;omega
  · rintro ⟨⟨x,a⟩,⟨⟨hx,le⟩,_⟩,rfl⟩
    exact ⟨x,hx,by simpa using le⟩

theorem total_peaks (h : D→I→B) (k A : ℕ)
    (expands : ∀S:Finset I,S.card≤k → A*S.card≤(visited h S).card)
    (S : Finset I) (cap : S.card≤k) (f : I→ℕ) :
    A*mass_ S f≤mass_ univ (peak h S f) := by
  let M:=S.sup f
  have upper (p:D×B) : peak h S f p≤M := by
    apply Finset.sup_le
    intro i hi
    split
    · exact le_sup hi
    · exact Nat.zero_le _
  rw [layers S f M (fun _ hi=>le_sup hi),layers univ _ M (fun p _=>upper p),Finset.mul_sum]
  apply sum_le_sum;intro j _
  rw [peak_level]
  exact expands _ ((card_filter_le ..).trans cap)

end Paper7.NormalBarrier.SparseWalshCI.Collisions
#print axioms Paper7.NormalBarrier.SparseWalshCI.Collisions.total_peaks
