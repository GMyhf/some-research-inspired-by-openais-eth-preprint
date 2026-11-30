import Paper7.AlgebraMixedDraw
import Mathlib.Algebra.Order.Ring.Pow

/-! Deterministic common disjoint switches from the local four-vertex
count. The potential sums 2^(-hits) over the genuine physical cuts.
A newly used vertex never occurs in any later switch. -/

namespace Paper7.MixedDraw
open Finset MainAverage
open scoped Classical BigOperators

variable {V Q:Type} [Fintype V] [DecidableEq V] [Fintype Q] {N:ℕ}

def used : List (Draw V)→Finset V
  | []=>∅
  | z::xs=>(univ.image (points z))∪used xs

def Legal : List (Draw V)→Prop
  | []=>True
  | z::xs=>valid (used xs) z ∧ Legal xs

omit [Fintype V] in
theorem used_size (xs:List (Draw V)) : (used xs).card≤4*xs.length := by
  induction xs with
  | nil=>simp [used]
  | cons z xs ih=>
    have h:=card_union_le (univ.image (points z)) (used xs)
    have hi: (univ.image (points z)).card≤4:=card_image_le.trans_eq (by simp)
    change _≤4*(xs.length+1)
    exact h.trans (by omega)

def count (C:Arc V→Bool) (xs:List (Draw V)) := xs.countP (fun z=>C (first z)!=C (second z))
def wgt (j:ℕ) : ℚ := (2:ℚ)⁻¹^j
def potential (C:Q→Arc V→Bool) (xs:List (Draw V)) := ∑q,wgt (count (C q) xs)
noncomputable def update (C:Q→Arc V→Bool) (U:Finset V) (w:Q→ℚ) (z:Draw V) :=
  ∑q,(w q-(w q/2)*indicator (hit (C q) U z))

omit [Fintype V] in
theorem real_update (C:Q→Arc V→Bool) (xs:List (Draw V)) (z:Draw V) (ok:valid (used xs) z) :
    potential C (z::xs)=update C (used xs) (fun q=>wgt (count (C q) xs)) z := by
  apply sum_congr rfl
  intro q _
  by_cases h:C q (first z)=C q (second z)
  · simp [count,wgt,hit,indicator,h]
  · simp [count,wgt,hit,indicator,h,ok,pow_succ,bne_iff_ne.mpr h];ring

theorem hit_prob [Nonempty (Fin N)] (C:Arc (Fin N)→Bool) (U:Finset (Fin N))
    (red:N*(N-1)≤20*(colors C false).card) (blue:N*(N-1)≤20*(colors C true).card)
    (small:1000*(U.card+2)≤N) :
    (1:ℚ)/8192≤mean (fun z=>indicator (hit C U z)) := by
  rw [mean,sum_indicator_card]
  have d:=density C U red blue small
  have pos:(0:ℚ)<Fintype.card (Draw (Fin N)):=by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ pos).mpr
  have cq:(Fintype.card (Draw (Fin N)):ℚ)≤8192*Fintype.card {z //hit C U z}:=by exact_mod_cast d
  linarith only [cq]

theorem next [Nonempty Q] [Nonempty (Fin N)] (C:Q→Arc (Fin N)→Bool) (xs:List (Draw (Fin N)))
    (balanced:∀q h,N*(N-1)≤20*(colors (C q) h).card)
    (small:1000*((used xs).card+2)≤N) :
    ∃z,valid (used xs) z ∧ potential C (z::xs)≤potential C xs*(16383/16384) := by
  let w:=fun q=>wgt (count (C q) xs)
  have pos(q:Q):0<w q:=by dsimp [w,wgt];positivity
  have posT:0<potential C xs:=sum_pos (fun q _=>pos q) univ_nonempty
  let U:=used xs
  let f:=fun z=>update C U w z
  obtain ⟨z,good⟩:=exists_le_mean f
  have cardD:(Fintype.card (Draw (Fin N)):ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have mean_weight (q:Q) : mean (fun z:Draw (Fin N)=> w q-(w q/2)*indicator (hit (C q) U z))≤w q*(16383/16384) := by
    have hp:=hit_prob (C q) U (balanced q false) (balanced q true) small
    rw [mean_sub,mean_const]
    have eq: mean (fun z:Draw (Fin N)=>(w q/2)*indicator (hit (C q) U z))=
        (w q/2)*mean (fun z=>indicator (hit (C q) U z)) := by simp only [mean,←Finset.mul_sum];ring
    rw [eq]
    have mul:=mul_le_mul_of_nonneg_left hp (div_nonneg (pos q).le (by norm_num : (0:ℚ)≤2))
    linarith only [mul]
  have cap:f z≤potential C xs*(16383/16384) := calc
    _≤mean f := good
    _=∑q,mean (fun u:Draw (Fin N)=>w q-(w q/2)*indicator (hit (C q) U u)) := mean_sum _
    _≤∑q,w q*(16383/16384) := sum_le_sum fun q _=>mean_weight q
    _=_ := (sum_mul ..).symm
  have ok:valid U z:=by
    by_contra h
    have eq:f z=potential C xs:=by simp [f,update,indicator,hit,h,potential,w]
    rw [eq] at cap;linarith only [cap,posT]
  exact ⟨z,ok,(real_update C xs z ok).le.trans cap⟩

theorem sequence [Nonempty Q] [Nonempty (Fin N)] (C:Q→Arc (Fin N)→Bool) (k:ℕ)
    (balanced:∀q h,N*(N-1)≤20*(colors (C q) h).card) (room:1000*(4*k+2)≤N) :
    ∃xs:List (Draw (Fin N)),xs.length=k ∧ Legal xs ∧
       potential C xs≤Fintype.card Q*(16383/16384)^k := by
  induction k with
  | zero=>exact ⟨[],rfl,True.intro,by simp [potential,wgt,count]⟩
  | succ k ih=>
    obtain ⟨xs,len,ok,price⟩:=ih (by omega)
    have sm:=used_size xs;rw [len] at sm
    obtain ⟨z,hv,hp⟩:=next C xs balanced (by omega)
    exact ⟨z::xs,by simp [len],⟨hv,ok⟩,hp.trans (by rw [pow_succ,←mul_assoc];exact mul_le_mul_of_nonneg_right price (by norm_num))⟩

theorem half_block : (16383/16384:ℚ)^16384≤1/2 := by
  have h:=one_add_mul_le_pow (a:=(1/16383:ℚ)) (by norm_num) 16384
  have base:(16383/16384:ℚ)=(1+1/16383)⁻¹:=by norm_num
  rw [base,inv_pow,inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by norm_num:0<(2:ℚ))).mpr
  have two:(2:ℚ)≤1+16384*(1/16383):=by norm_num
  simpa only [Nat.cast_ofNat,one_mul] using two.trans h

theorem decay (k:ℕ) : (16383/16384:ℚ)^k≤wgt (k/16384) := by
  calc
    _≤(16383/16384:ℚ)^(16384*(k/16384)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le ..)
    _=((16383/16384:ℚ)^16384)^(k/16384) := pow_mul ..
    _≤(1/2:ℚ)^(k/16384) := pow_le_pow_left₀ (by positivity) half_block _
    _=_ := by simp [wgt]

theorem all_cuts [Nonempty Q] [Nonempty (Fin N)] (C:Q→Arc (Fin N)→Bool) (k:ℕ)
    (balanced:∀q h,N*(N-1)≤20*(colors (C q) h).card) (room:1000*(4*k+2)≤N) :
    ∃xs:List (Draw (Fin N)),xs.length=k ∧ Legal xs ∧
      ∀q,k/16384≤count (C q) xs+Nat.clog 2 (Fintype.card Q) := by
  obtain ⟨xs,len,ok,h⟩:=sequence C k balanced room
  refine ⟨xs,len,ok,fun q=>?_⟩
  let l:=Nat.clog 2 (Fintype.card Q)
  have cap:(Fintype.card Q:ℚ)≤(2:ℚ)^l:=by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (Fintype.card Q)
  have term:wgt (count (C q) xs)≤potential C xs:=single_le_sum (f:=fun i:Q=>wgt (count (C i) xs))
    (fun _ _=>by unfold wgt;positivity) (mem_univ q)
  have bound:=term.trans (h.trans (mul_le_mul cap (decay k) (by positivity) (by positivity)))
  change _≤(2:ℚ)^l*((2:ℚ)⁻¹)^(k/16384) at bound
  rw [wgt,inv_pow,inv_eq_one_div,inv_pow,inv_eq_one_div,mul_one_div] at bound
  have ex: (2:ℚ)^(k/16384)≤(2:ℚ)^(count (C q) xs+l) := by
    rw [pow_add];have hh:=(div_le_div_iff₀ (by positivity) (by positivity)).mp bound
    linarith only [hh,mul_comm ((2:ℚ)^l) ((2:ℚ)^(count (C q) xs))]
  exact (pow_le_pow_iff_right₀ (by norm_num:1<(2:ℚ))).mp ex

#print axioms next
#print axioms sequence
#print axioms all_cuts
end Paper7.MixedDraw
