import Paper7.AlgebraAnalysisSplit
import SeparatedRank
import IntegralOutputTransfer

/-! Parity of the ordinary four-switch count gives the full identity
minor on the analysis partition, and the simultaneous dot inequalities
are the actual endpoint-count deficits of separated terms. -/

namespace Paper7.SwitchRank

open Finset MainAverage AnalysisSplit BangCore SeparatedRank HCSwitch
open scoped Classical BigOperators

variable {Q J T:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype J] [DecidableEq J] [Fintype T]
  {R K F:Type} [CommRing R] [Field K] [Field F]

def firstOwn (X Y:Q→J→Bool) (δ:J→Bool) (q:Q) (i:J) := if δ i then X q i else Y q i
def lastOwn (X Y:Q→J→Bool) (δ:J→Bool) (q:Q) (i:J) := if δ i then Y q i else X q i
def part (f:J→Bool) := univ.filter (fun i=>f i=true)

omit [DecidableEq J] in
theorem sum_bits (f:J→Bool) : (∑i,(f i).toNat:ℚ)=(part f).card := by
  rw [part,←Finset.sum_boole]
  apply sum_congr rfl;intro i _;cases f i <;> norm_num

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
omit [DecidableEq J] in
theorem dot_counts (X Y:Q→J→Bool) (δ:J→Bool) (q:Q) :
    dot (vec X Y q) (bitSign ∘ δ)=(part (firstOwn X Y δ q)).card-(part (lastOwn X Y δ q)).card := by
  rw [←sum_bits,←sum_bits,dot,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  cases a:δ i <;> cases b:X q i <;> cases c:Y q i <;> norm_num [vec,bitSign,firstOwn,lastOwn,Function.comp_def,a,b,c]

omit [Field K] in
omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem deficit (X Y:Q→J→Bool) (δ:J→Bool) (q:Q) (h:ℕ)
    (m:(h:ℚ)≤|dot (vec X Y q) (bitSign ∘ δ)|) (t:CutTerm J K)
    (r:t.rowPart=part (firstOwn X Y δ q)) (c:t.colPart=part (lastOwn X Y δ q)) :
    h≤t.imbalance := by
  rw [dot_counts,←r,←c] at m
  unfold CutTerm.imbalance
  by_cases e:t.rowPart.card≤t.colPart.card
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast e))] at m
    have z:(h:ℚ)+t.rowPart.card≤t.colPart.card:=by linarith only [m]
    have zz:h+t.rowPart.card≤t.colPart.card:=by exact_mod_cast z
    omega
  · have e':t.colPart.card≤t.rowPart.card:=by omega
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast e'))] at m
    have z:(h:ℚ)+t.colPart.card≤t.rowPart.card:=by linarith only [m]
    have zz:h+t.colPart.card≤t.rowPart.card:=by exact_mod_cast z
    omega

def signs (δ x y:J→Bool) (j:J) (h:Bool) := if h=!(δ j) then x j else !(y j)

theorem bit_block (δ x y:Bool) (two:(2:F)=0) :
    (if false=!δ then x else !y).toNat+(if true=!δ then x else !y).toNat=(if x=y then (1:F) else 0) := by
  cases δ <;> cases x <;> cases y <;> norm_num [two] <;> exact two

omit [DecidableEq J] in
theorem count_residue (δ x y:J→Bool) (two:(2:F)=0) :
    ((∏i,((signs δ x y i false).toNat+(signs δ x y i true).toNat):ℕ):F)=if x=y then 1 else 0 := by
  push_cast
  simp_rw [signs,bit_block (F:=F) _ _ _ two]
  by_cases e:x=y
  · subst y;simp
  · obtain ⟨i,hi⟩:∃i,x i≠y i:=by by_contra! h;exact e (funext h)
    rw [if_neg e];exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem integral_rank (φ:R→+*K) (ψ:R→+*F) (inj:Function.Injective φ) (two:(2:F)=0)
    (δ:J→Bool) (W:Matrix (J→Bool) (J→Bool) R)
    (res:∀x y,ψ (W x y)=((∏i,((signs δ x y i false).toNat+(signs δ x y i true).toNat):ℕ):F)) :
    (φ.mapMatrix W).rank=2^Fintype.card J := by
  have eq:ψ.mapMatrix W=1:=by ext x y;rw [Matrix.one_apply];exact (res x y).trans (count_residue δ x y two)
  have h:=IntegralOutputTransfer.full_rank_of_residue φ ψ inj W 1 eq (by simp)
  simpa only [Fintype.card_fun,Fintype.card_bool] using h

theorem signed_price (X Y:Q→J→Bool) (d:ℕ)
    (eps:∀q,(2:ℚ)*d*Fintype.card Q≤crossings X Y q) (noise:(Fintype.card Q:ℚ)*Fintype.card J≤(d:ℚ)^2) :
    ∃δ:J→Bool,∀(φ:R→+*K) (ψ:R→+*F) (_:Function.Injective φ) (_:(2:F)=0)
      (W:Matrix (J→Bool) (J→Bool) R)
      (_:∀x y,ψ (W x y)=((∏i,((signs δ x y i false).toNat+(signs δ x y i true).toNat):ℕ):F))
      (terms:T→CutTerm J K) (q:T→Q) (_:φ.mapMatrix W=∑t,(terms t).matrix)
      (_:∀t,(terms t).rowPart=part (firstOwn X Y δ (q t)))
      (_:∀t,(terms t).colPart=part (lastOwn X Y δ (q t))), 2^d≤Fintype.card T := by
  obtain ⟨δ,good⟩:=margin X Y d eps noise
  refine ⟨δ,?_⟩
  intro φ ψ inj two W res terms q sum r c
  exact separated_barrier terms _ (integral_rank φ ψ inj two δ W res) sum d
    (fun t=>deficit X Y δ (q t) d (good _) (terms t) (r t) (c t))

#print axioms dot_counts
#print axioms count_residue
#print axioms integral_rank
#print axioms signed_price
end Paper7.SwitchRank
