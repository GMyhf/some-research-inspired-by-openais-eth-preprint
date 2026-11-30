import Paper7.AlgebraPermissionRejectedPairs
import Paper7.AlgebraPairRounding

/-! Disjoint candidate quadruples with genuine copy marks, a biased
orientation and optional rejection. The same sample pays for every signed
statistic and for the number of retained blocks. -/

namespace Paper7.PermissionMarkedDraw

open Finset MainAverage PairBias DrawLaw TourSampling BangCore VectorRounding
open scoped BigOperators Classical

variable {E J Q : Type} [Fintype E] [Fintype J] [Nonempty J] [Fintype Q] {N k : ℕ}
  (e : Live N J ≃ E) (bias : E→ℚ) (v : Q→E×E→Bool→ℚ)

def owners (a : Arrow (Fin N)×Arrow (Fin N)) (js : J×J) := (e (a.1,js.1),e (a.2,js.2))

noncomputable def orient (q : Q) (p : E×E) := ∑ o : Bool, PairRounding.prob (inclination bias p) o * v q p o

noncomputable def read (q : Q) (a : Arrow (Fin N)×Arrow (Fin N)) :=
  mean (fun js:J×J=>orient bias v q (owners e a js))

def draw (q : Q) (a : Arrow (Fin N)×Arrow (Fin N)) (m : PairRounding.Option J) :=
  v q (owners e a m.1) m.2

omit [Fintype E] [Fintype Q] [Nonempty J] in
theorem mark_law (q : Q) (a : Arrow (Fin N)×Arrow (Fin N)) :
    VectorRounding.expect (PairRounding.measure (bias ∘ e) a) (draw e v q a) = read e bias v q a := by
  unfold VectorRounding.expect
  rw [Fintype.sum_prod_type]
  simp only [PairRounding.measure,draw,mul_assoc,←mul_sum]
  rw [mul_sum]
  exact CommonBias.avg (E:=J×J) (fun js => orient bias v q (owners e a js))

variable (bb : ∀ x, |bias x|≤1) (vb : ∀ q p o, |v q p o|≤1)

include bb vb in
omit [Fintype E] [Fintype Q] in
theorem bounded (q : Q) (p : E×E) : |orient bias v q p| ≤ 1 := by
  apply (abs_sum_le_sum_abs ..).trans
  rw [←PairRounding.total (inclination bias p)]
  apply sum_le_sum
  intro o _
  have pos := PairRounding.prob_nonneg _ (inc_cap bias bb p) o
  rw [abs_mul,abs_of_nonneg pos]
  exact (mul_le_mul_of_nonneg_left (vb q p o) pos).trans_eq (mul_one _)

omit [Fintype Q] [Nonempty J] in
theorem independent (q : Q) : mean (read e bias v q) = mean (orient bias v q) := by
  let a := Equiv.prodProdProdComm (Arrow (Fin N)) (Arrow (Fin N)) J J
  have h := MainConditional.mean_equiv (a.trans (e.prodCongr e)) (orient bias v q)
  rw [DrawLaw.product] at h
  exact h

include bb vb in
omit [Fintype Q] in
theorem sample (large : 8≤N) (q : Q) :
    |mean (fun p:End4↪Fin N=>read e bias v q (split p)) - mean (orient bias v q)|≤8/N := by
  rw [←independent e bias v q]
  exact two large _ (fun a=>mean_abs _ _ (fun js=>bounded bias v bb vb q _))

include bb vb in
theorem simultaneous (large : 8≤N) (fit : 6*k≤N) (m : Q→ℕ)
    (slack : ∀ q, 33*Fintype.card Q*(k:ℚ)≤(m q:ℚ)^2) (min_ : ∀ q, 2≤m q) :
    ∃ σ : Equiv.Perm (Fin N), ∃ marks : Fin k→PairRounding.Option J,
    ∀ q, |(∑ i, draw e v q (split (project (BlockSpread.actual fit i) σ)) (marks i)) -
      k*mean (orient bias v q)| ≤ 3*m q := by
  let f (q:Q) (a:End4↪Fin N) := read e bias v q (split a)
  have cap (q:Q) (a:End4↪Fin N) : |f q a|≤1 := mean_abs _ _ (fun js=>bounded bias v bb vb q _)
  obtain ⟨σ,H⟩ := BlockSpread.common large fit f cap
  let a (i:Fin k) := split (project (BlockSpread.actual fit i) σ)
  let w (i:Fin k) := PairRounding.measure (bias ∘ e) (a i)
  have pos (i) (x:PairRounding.Option J) : 0≤w i x := by
    apply mul_nonneg (by unfold CommonBias.mu;positivity)
    exact PairRounding.prob_nonneg _ (inc_cap (bias ∘ e) (fun z=>bb _) _) _
  obtain ⟨marks,hr⟩ := VectorRounding.all w pos (fun i=>PairRounding.mass (bias ∘ e) (a i))
    (fun q i=>draw e v q (a i)) (fun q i x=>vb q _ x.2)
  refine ⟨σ,marks,fun q=>?_⟩
  let D := ∑ i, draw e v q (a i) (marks i)
  let S := ∑ i, read e bias v q (a i)
  let A := k * mean (f q)
  let T := k * mean (orient bias v q)
  have close {z:ℚ} (h:z^2≤(m q:ℚ)^2) : |z|≤m q :=
    (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp ((sq_abs z).le.trans h)
  have marksClose : |D-S|≤m q := by
    apply close
    have h := hr q
    simp only [w,mark_law,Fintype.card_fin,sum_sub_distrib] at h
    exact h.trans (by nlinarith only [slack q,show (0:ℚ) ≤ (Fintype.card Q : ℚ)*k by positivity])
  have sampleClose : |S-A|≤m q := close ((H q).trans (slack q))
  have meanClose : |A-T|≤m q := by
    dsimp only [A,T]
    rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (sample e bias v bb vb large q) (Nat.cast_nonneg (α:=ℚ) k)).trans
    have npos : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
    have kn : (6:ℚ)*k≤N := by exact_mod_cast fit
    rw [←mul_div_assoc]
    exact ((div_le_iff₀ npos).mpr (by linarith : (k:ℚ)*8≤2*N)).trans (by exact_mod_cast min_ q)
  change |D-T|≤_
  calc
    _ = |(D-S)+(S-A)+(A-T)| := by ring_nf
    _ ≤ |D-S|+|S-A|+|A-T| := (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ _ := by linarith only [marksClose,sampleClose,meanClose]

#print axioms independent
#print axioms sample
#print axioms simultaneous

end Paper7.PermissionMarkedDraw
