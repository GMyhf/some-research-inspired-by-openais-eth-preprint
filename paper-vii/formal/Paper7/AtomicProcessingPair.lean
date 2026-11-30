import Paper7.AtomicProcessingIndicator
import Paper7.AlgebraDecisionMinor

/-! Full image and middle-slice image of the nonlinear Hamiltonian readout.
The two pair wires remain distinct until the specified scalar projection. -/
namespace Paper7.AtomicProcessing
open Finset FinitePrecision
open scoped BigOperators
variable {k : ℕ}

def absent (X Y : Finset (Fin k)) : ℕ := (X∪Y)ᶜ.card

theorem all_absent (m : ℕ) : (∃X Y : Finset (Fin k), absent X Y=m) ↔ m≤k := by
  constructor
  · rintro ⟨X,Y,rfl⟩
    simpa only [Fintype.card_fin] using card_le_univ ((X∪Y)ᶜ)
  · intro hm
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin k))) (n:=m) (by simpa using hm)
    exact ⟨Sᶜ,∅,by simp [absent,hs]⟩

theorem intersection (a : ℕ) (X Y : Finset (Fin k)) (hx : X.card=a) (hy : Y.card=k-a) :
    absent X Y=(X∩Y).card := by
  have ha : a≤k := by simpa only [Fintype.card_fin,hx] using card_le_univ X
  have hi := card_union_add_card_inter X Y
  simp only [absent,card_compl,Fintype.card_fin]
  omega

theorem slice_image (a m : ℕ) (small : 2*a≤k) :
    (∃X Y : Finset (Fin k), X.card=a ∧ Y.card=k-a ∧ absent X Y=m) ↔ m≤a := by
  constructor
  · rintro ⟨X,Y,hx,hy,hm⟩
    rw [←hm,intersection a X Y hx hy,←hx]
    exact card_le_card inter_subset_left
  · intro hm
    obtain ⟨X,_,hx⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin k))) (n:=a) (by simp; omega)
    obtain ⟨A,hA,hca⟩ := exists_subset_card_eq (s:=X) (n:=m) (by omega)
    obtain ⟨B,hB,hcb⟩ := exists_subset_card_eq (s:=Xᶜ) (n:=k-a-m) (by rw [card_compl,Fintype.card_fin,hx]; omega)
    have disj : Disjoint A B := Finset.disjoint_left.mpr
      (fun i hi hb => (Finset.mem_compl.mp (hB hb)) (hA hi))
    have hy : (A∪B).card=k-a := by rw [card_union_of_disjoint disj,hca,hcb]; omega
    refine ⟨X,A∪B,hx,hy,?_⟩
    rw [intersection a X _ hx hy]
    have eq : X∩(A∪B)=A := by
      ext i; simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨hi,h|h⟩
        · exact h
        · exact False.elim (mem_compl.mp (hB h) hi)
      · intro h; exact ⟨hA h,Or.inl h⟩
    rw [eq,hca]

def sourceBits (X : Finset (Fin k)) (i : Fin k) : Bool := decide (i∈X)

def missingSum (X Y : Finset (Fin k)) : ℤ :=
  ∑i : Fin k,(1-((sourceBits X i).toNat:ℤ))*(1-((sourceBits Y i).toNat:ℤ))

theorem scalar_sum (X Y : Finset (Fin k)) : missingSum X Y=(absent X Y:ℤ) := by
  unfold missingSum
  have term (i : Fin k) : (1-((sourceBits X i).toNat:ℤ))*(1-((sourceBits Y i).toNat:ℤ)) =
      if i∈(X∪Y)ᶜ then 1 else 0 := by
    by_cases h : i∈X <;> by_cases t : i∈Y <;> simp [sourceBits,h,t]
  simp only [term,Finset.sum_boole,absent]
  congr 2
  ext i; simp

def indicatorProduct (X Y : Finset (Fin k)) : ℤ :=
  ∏i : Fin k, (1-(1-((sourceBits X i).toNat:ℤ))*(1-((sourceBits Y i).toNat:ℤ)))

theorem retained_decision (X Y : Finset (Fin k)) :
    indicatorProduct X Y = (if absent X Y=0 then 1 else 0) := by
  by_cases h : absent X Y=0
  · rw [if_pos h]
    have all : X∪Y=univ := by
      apply Finset.eq_univ_of_card
      have hu := card_le_univ (X∪Y)
      simp only [absent,card_compl,Fintype.card_fin] at h
      simp only [Fintype.card_fin] at hu ⊢
      omega
    apply prod_eq_one
    intro i _
    have hi : i∈X∪Y := all ▸ mem_univ i
    rcases mem_union.mp hi with hx|hy
    · simp [sourceBits,hx]
    · simp [sourceBits,hy]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have missing : i∉X ∧ i∉Y := by simpa using hi
    apply prod_eq_zero (mem_univ i)
    simp [sourceBits,missing.1,missing.2]

def pairSigns (X Y : Finset (Fin k)) (i : Fin k) (b : Bool) := if b then sourceBits Y i else sourceBits X i

theorem retained_count (X Y : Finset (Fin k)) :
    (∏i : Fin k,((pairSigns X Y i false).toNat+(pairSigns X Y i true).toNat)) =
      ∏i : Fin k,((sourceBits X i).toNat+(sourceBits Y i).toNat) := rfl

theorem high_readout (k m : ℕ) (hm : m≤k) :
    (2^(Nat.clog 2 (k+1))-m).testBit (Nat.clog 2 (k+1))=decide (m=0) := by
  by_cases h : m=0
  · simp [h]
  have hbound := Nat.le_pow_clog (by decide : 1<2) (k+1)
  rw [Nat.testBit_lt_two_pow (by omega : 2^Nat.clog 2 (k+1)-m < 2^Nat.clog 2 (k+1)),decide_eq_false h]

theorem original_path_prices {d : ℕ} (hd : 0<d) (R p : ℕ) :
    let b := Nat.log 2 R
    let q := b/d
    let r := b%d
    (∃ paths,ProfileGate (fun _:Unit=>R+1) paths (p+1) (zeroWord R (p+1)) ∧
      PathBounds paths d (optimalLoss d q r) (optimalPeak q r)) ∧
    ∀paths t m,ProfileGate (fun _:Unit=>R+1) paths (p+1) (zeroWord R (p+1)) →
      PathBounds paths d t m → optimalLoss d q r≤t ∧ optimalPeak q r≤m := by
  simpa only [indicator_depth] using sharp_path_prices hd (p+1) (zeroWord R (p+1))

end Paper7.AtomicProcessing
