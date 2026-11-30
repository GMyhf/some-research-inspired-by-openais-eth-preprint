import Paper7.FourCloneMomentLayoutBudget

/-! Uniform bit bounds for every intermediate conditional-expectation
score, including partial sums taken before any public block has been
fixed. The integer scale is the same q^12 at every search step. -/
noncomputable section
namespace Paper7.FourCloneMoment.Conditional
open scoped Classical BigOperators
variable {n q h:ℕ}
def binary (t:Term n q h):Prop:=∀v,t.value v=0 ∨ t.value v=1
theorem term_bounds (x:Seed n q) (t:Term n q h) (small:binary t):
    0≤term x t ∧ term x t≤(q:ℤ)^h:=by
  have low (v:t.used→Fin q):0≤t.value (fill x t v):=by rcases small (fill x t v) with z|z <;>omega
  have high (v:t.used→Fin q):t.value (fill x t v)≤1:=by rcases small (fill x t v) with z|z <;>omega
  have bound:(∑v:t.used→Fin q,t.value (fill x t v))≤(q:ℤ)^t.used.card:=by
    apply (Finset.sum_le_sum (fun v _=>high v)).trans_eq
    simp
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun v _=>low v))
  · unfold term;apply (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq
    rw [←pow_add,Nat.sub_add_cancel t.bound]
theorem partial_score (x:Seed n q) (T:List (Term n q h)) (small:∀t∈T,binary t):
    0≤score T x ∧ score T x≤(q:ℤ)^h*T.length:=by
  induction T with
  | nil=>simp [score]
  | cons t ts ih=>
    obtain ⟨lo,hi⟩:=ih (fun u hu=>small u (List.mem_cons_of_mem _ hu))
    obtain ⟨first,last_⟩:=term_bounds x t (small t (List.mem_cons_self ..))
    change 0≤term x t+score ts x ∧ _≤(q:ℤ)^h*(ts.length+1)
    exact ⟨add_nonneg first lo,(add_le_add last_ hi).trans_eq (by ring)⟩
end Paper7.FourCloneMoment.Conditional
noncomputable section
namespace Paper7.FourCloneMoment.CollisionTerms
open Conditional
open scoped Classical BigOperators
variable {J A E C:Type} [DecidableEq J] [Inhabited A] [Fintype E] [DecidableEq C] {n q h:ℕ}
variable (keys:J≃Fin n) (alphabet:A≃Fin q) (color:(J→A)→E→C) (support:E→Finset J)
theorem zero_one (small:∀e,(support e).card≤h) (t:Term n q (h+h)) (ht:t∈collisions keys alphabet color support small):binary t:=by
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp ht
  intro v
  change (if _ then (1:ℤ) else 0)=0 ∨ (if _ then (1:ℤ) else 0)=1
  split <;>simp
end Paper7.FourCloneMoment.CollisionTerms
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF Conditional CollisionTerms
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3) {n q k:ℕ}
variable (ids:Key G K≃Fin n) (letters:Tape k≃Fin q)
omit [Fintype K] in
theorem score_range (x:Seed n q):
    let T:=layoutTerms G key regular ids letters;0≤score T x ∧ score T x≤(cap q T.length:ℤ):=by
  classical
  dsimp only;unfold cap;push_cast;apply partial_score
  intro t ht
  rcases List.mem_append.mp ht with a|b
  · exact zero_one _ _ _ _ _ _ a
  · exact zero_one _ _ _ _ _ _ b
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.score_range
