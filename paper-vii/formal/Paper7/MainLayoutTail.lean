import Paper7.MainLayoutSpectrum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Powerset

/-! Counting the actually emitted measurement rows. The numerator below is
the finite binomial tail with negative-site probability (r-1)/(2r). -/

namespace Paper7.MainLayout
open scoped BigOperators

def minusPairs (r:ℕ) : Finset (Fin r×Fin r) := Finset.univ.filter (fun p => p.2<p.1)

theorem minusPairs_card (r:ℕ) : (minusPairs r).card=r*(r-1)/2 := by
  classical
  have small (a:Fin r) : Finset.univ.filter (fun b : Fin r => b<a)=Finset.Iio a := by ext b; simp
  calc
    _ = ∑ p:Fin r×Fin r, if p.2<p.1 then 1 else 0 := by simp [minusPairs]
    _ = ∑ a:Fin r, a.val := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp [small]
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j => j) r,Finset.sum_range_id]

variable {T:Type} [Fintype T] [DecidableEq T]

theorem site_fiber (r:ℕ) (s:Finset T) :
    (Finset.univ.filter (fun k:Label T (Fin r) => negativeSites k=s)).card =
      (minusPairs r).card^s.card * (r*r-(minusPairs r).card)^(Fintype.card T-s.card) := by
  classical
  let N := minusPairs r
  let options (i:T) := if i∈s then N else Nᶜ
  have eq : Finset.univ.filter (fun k:Label T (Fin r) => negativeSites k=s)=Fintype.piFinset options := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h t
      have ht : t∈s ↔ (k t).2<(k t).1 := by rw [←h]; simp [negativeSites]
      by_cases hm:t∈s
      · simpa [options,N,minusPairs,hm] using ht.mp hm
      · simpa [options,N,minusPairs,hm] using (le_of_not_gt (fun H => hm (ht.mpr H)))
    · intro h
      ext t
      change t∈Finset.univ.filter (fun v => (k v).2<(k v).1) ↔ _
      have ht := h t
      by_cases hm:t∈s <;> simpa [options,N,minusPairs,hm] using ht
  rw [eq,Fintype.card_piFinset]
  have ec : Finset.univ.filter (fun i => i∉s)=sᶜ := by ext; simp
  simp [options,apply_ite,Finset.prod_ite,N,Finset.card_compl,Fintype.card_prod,ec]

def binomialTail (q r lo k:ℕ) :=
  ∑ j∈(Finset.range (q+1)).filter (fun j => ¬(lo≤j ∧ j≤lo+k)),
    q.choose j * (r*(r-1)/2)^j * (r*r-r*(r-1)/2)^(q-j)

theorem measurement_count (r lo k:ℕ) :
    (measurementRows (T := T) (A := Fin r) lo k).card = binomialTail (Fintype.card T) r lo k := by
  classical
  let outside (j:ℕ) := ¬(lo≤j ∧ j≤lo+k)
  let ns := (Finset.range (Fintype.card T+1)).filter outside
  let sets := Finset.univ.filter (fun s : Finset T => outside s.card)
  let rows := measurementRows (T := T) (A := Fin r) lo k
  let val (j:ℕ) := (minusPairs r).card^j*(r*r-(minusPairs r).card)^(Fintype.card T-j)
  have enters (b:Label T (Fin r)) (hb:b∈rows) : negativeSites b∈sets :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩
  have exactFiber (s:Finset T) (hs:s∈sets) : rows.filter (fun b => negativeSites b=s)=
      Finset.univ.filter (fun b:Label T (Fin r) => negativeSites b=s) := by
    ext b
    have ho := (Finset.mem_filter.mp hs).2
    simp only [rows,measurementRows,Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
    intro eq; change outside (negativeSites b).card; rw [eq]; exact ho
  have cardset (s:Finset T) (hs:s∈sets) : s.card∈ns := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)),(Finset.mem_filter.mp hs).2⟩
  have bySize (j:ℕ) (hj:j∈ns) : sets.filter (fun s => s.card=j)=(Finset.univ : Finset T).powersetCard j := by
    ext s
    simp only [sets,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ]
    exact ⟨And.right,fun h => ⟨h ▸ (Finset.mem_filter.mp hj).2,h⟩⟩
  calc
    _ = ∑ s∈sets, (rows.filter (fun b => negativeSites b=s)).card := by
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
        (Finset.sum_fiberwise_of_maps_to (g := negativeSites) enters (fun _ => (1:ℕ))).symm
    _ = ∑ s∈sets, val s.card := Finset.sum_congr rfl (fun s hs => by rw [exactFiber s hs,site_fiber])
    _ = ∑ j∈ns, ∑ s∈sets.filter (fun s => s.card=j), val s.card :=
      (Finset.sum_fiberwise_of_maps_to (g := Finset.card) cardset _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [bySize j hj]
      calc
        _ = ∑ _s∈(Finset.univ : Finset T).powersetCard j, val j :=
          Finset.sum_congr rfl (fun s hs => congrArg val (Finset.mem_powersetCard.mp hs).2)
        _ = _ := by simp [val,minusPairs_card,Nat.mul_assoc]

end Paper7.MainLayout

#print axioms Paper7.MainLayout.minusPairs_card
#print axioms Paper7.MainLayout.measurement_count
