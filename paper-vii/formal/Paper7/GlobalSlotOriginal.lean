import Paper7.GlobalSlotTarget
import Mathlib.Data.Finset.Lattice.Fold

/-! The actual least block scale, the common equal-scale specialization,
and the number of paid calls when every coordinate tuple and every
independently selectable corner is explicitly enumerated. -/
noncomputable section
namespace Paper7.GlobalSlot
open MvPolynomial Finset NumericalPrecision GlobalTaylor.Dyadic
open scoped Classical BigOperators
variable {J I F A:Type} [Fintype J] [Field F]

def minScale [Nonempty J] (h:J→ℕ):ℕ:=univ.inf' univ_nonempty h
theorem attained [Nonempty J] (h:J→ℕ):∃j,minScale h=h j:=by obtain ⟨j,_,e⟩:=univ.exists_mem_eq_inf' univ_nonempty h;exact ⟨j,e⟩
theorem minScale_le [Nonempty J] (h:J→ℕ) (j:J):minScale h≤h j:=Finset.inf'_le _ (mem_univ j)

theorem padic_two:Padic.addValuation (2:ℚ_[2])=1:=by
  rw [Padic.addValuation.apply (by norm_num),show (2:ℚ_[2]).valuation=1 from Padic.valuation_p];rfl

theorem original_precision [Nonempty J] (v:Val (K:=F)) (normal:v 2=1)
    (keys:Finset A) (select:A→J↪I) (value:A→F) (s:J↪I) (b:I→J) (hs:∀j,b (s j)=j) (hr:∀a∈keys,∀j,b (select a j)=j)
    (h:J→ℕ) (p lam:ℤ) (P:MvPolynomial I F) (clear:∀m,At v 0 (coeff m (C ((2:F)^lam)*P)))
    (samples:∀u,Error v p (eval (sparse s b h u) P) (eval (sparse s b h u) (target keys select value))):
    Error v (min (p-volume h) ((minScale h:ℤ)-lam)) (SlotCoeff s P) (SlotCoeff s (target keys select value)):=
  original v normal keys select value s b hs hr h _ (minScale_le h) p lam P (sparse_common v normal s lam P clear) samples

theorem uniform (v:Val (K:=F)) (normal:v 2=1) (keys:Finset A) (select:A→J↪I) (value:A→F)
    (s:J↪I) (b:I→J) (hs:∀j,b (s j)=j) (hr:∀a∈keys,∀j,b (select a j)=j)
    (p k lam:ℕ) (P:MvPolynomial I F) (clear:∀m,At v 0 (coeff m (C ((2:F)^(lam:ℤ))*P)))
    (guard:(Fintype.card J+1)*k+Fintype.card J*lam≤p)
    (samples:∀u,Error v p (eval (sparse s b (fun _=>k+lam) u) P) (eval (sparse s b (fun _=>k+lam) u) (target keys select value))):
    Error v k (SlotCoeff s P) (SlotCoeff s (target keys select value)):=by
  have e:=original v normal keys select value s b hs hr (fun _=>k+lam) (k+lam) (fun _=>le_rfl) p lam P (sparse_common v normal s _ P clear) samples
  apply error_mono v _ e;apply le_min
  · have g:Fintype.card J*(k+lam)+k≤p:=by nlinarith only [guard]
    simp only [volume,sum_const,card_univ,smul_eq_mul,Nat.cast_mul,Nat.cast_add]
    have w:(Fintype.card J:ℤ)*((k:ℤ)+lam)+k≤p:=by exact_mod_cast g
    omega
  · simp

structure Enumeration (A J S:Type) where
  table:A→(J→Bool)→S
  calls:ℕ
  steps:ℕ

def allQueries [Fintype A] {S:Type} (call:A→(J→Bool)→S×ℕ):Enumeration A J S:=
    ⟨fun a u=>(call a u).1,∑_:A,∑_:J→Bool,1,univ.sum (fun a:A=>univ.sum (fun u:J→Bool=>(call a u).2+1))⟩

theorem all_queries {S:Type} {Data:J→Type} [∀j,Fintype (Data j)] (caller:(∀j,Data j)→(J→Bool)→S×ℕ):
    (allQueries caller).calls=(∏j,Fintype.card (Data j))*2^Fintype.card J ∧
    (allQueries caller).steps=(∑a:∀j,Data j,∑u:J→Bool,(caller a u).2)+(allQueries caller).calls:=by
  simp [allQueries,Finset.sum_add_distrib,Fintype.card_pi]

end Paper7.GlobalSlot
#print axioms Paper7.GlobalSlot.original_precision
#print axioms Paper7.GlobalSlot.all_queries
