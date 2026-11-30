import Paper7.AlgebraPermissionMarkedDraw

/-! Physical copy marks on disjoint candidate quadruples, jointly realizing
the number retained and all signed imbalances after both-owner rejection. -/

namespace Paper7.PermissionRetainedQuads

open Finset MainAverage PairBias DrawLaw TourSampling BangCore
open PermissionRejectedPairs PermissionMarkedDraw
open scoped Classical BigOperators

variable {E J Q : Type} [Fintype E] [Fintype J] [Nonempty J] [Fintype Q] {N k : ℕ}
  (e : Live N J ≃ E) (S : Finset E) [Nonempty S] (b : S→ℚ) (c : Q→E→Bool)

def keep (p : E×E) : Prop := p.1∈S ∧ p.2∈S

noncomputable def score (q : Option Q) (p : E×E) (o : Bool) : ℚ :=
  if keep S p then match q with
    | none => 1
    | some a => bitSign o * difference (c a) p
  else 0

omit [Fintype E] [Fintype Q] [Nonempty S] in
theorem limit (q : Option Q) (p : E×E) (o : Bool) : |score S c q p o|≤1 := by
  unfold score
  split
  · cases q with
    | none => norm_num
    | some a =>
      rw [abs_mul,show |bitSign o|=1 by cases o <;> norm_num [bitSign],one_mul]
      exact diff_cap .. 
  · norm_num

omit [Fintype E] [Fintype Q] [Nonempty S] in
theorem bias_cap (bb : ∀x, |b x|≤1) (p : E) : |mask S b p|≤1 := by
  unfold mask
  split
  · exact bb _
  · norm_num

omit [Fintype Q] in
theorem estimators :
    mean (orient (mask S b) (score S c) none)=(fraction S)^2 ∧ ∀ q,
    mean (orient (mask S b) (score S c) (some q))=
      (fraction S)^2 * mean (fun x:S=>b x*PairBias.centered (fun y:S=>c q y.val) x) := by
  have hist (p:E×E) : orient (mask S b) (score S c) none p=onlyBoth S (fun _=>1) p := by
    by_cases a : p.1∈S <;> by_cases d : p.2∈S <;>
      simp [orient,score,onlyBoth,keep,mask,a,d,PairRounding.prob]
    ring
  constructor
  · simp_rw [funext hist,mean_pair,mean_const,mul_one]
  · intro q
    have h(p:E×E) : orient (mask S b) (score S c) (some q) p =
       onlyBoth S (kernel b (fun z:S=>c q z.val)) p := by
      by_cases a : p.1∈S <;> by_cases d : p.2∈S
      · simp only [orient,score,keep,a,d,and_self,if_true,PairRounding.orient,onlyBoth,mask,dif_pos]
        simp [kernel,inclination,difference,bit,mask,a,d]
      all_goals simp [orient,score,keep,onlyBoth,mask,a,d]
    rw [funext h,covariance]

noncomputable def retained (fit : 6*k≤N) (σ : Equiv.Perm (Fin N)) (marks : Fin k→PairRounding.Option J) :=
  univ.filter (fun i=>keep S (owners e (split (project (BlockSpread.actual fit i) σ)) (marks i).1))

noncomputable def signed (fit : 6*k≤N) (σ : Equiv.Perm (Fin N)) (marks : Fin k→PairRounding.Option J) (q : Q) :=
  ∑ i∈retained e S fit σ marks, bitSign (marks i).2 *
    difference (c q) (owners e (split (project (BlockSpread.actual fit i) σ)) (marks i).1)

omit [Fintype E] [Nonempty S] [Fintype Q] [Fintype J] [Nonempty J] in
theorem tally (fit : 6*k≤N) (σ : Equiv.Perm (Fin N)) (marks : Fin k→PairRounding.Option J) :
    (∑ i, draw e (score S c) none (split (project (BlockSpread.actual fit i) σ)) (marks i)) =
      ((retained e S fit σ marks).card : ℚ) := by
  simp only [draw,score,retained,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

omit [Fintype E] [Nonempty S] [Fintype Q] [Fintype J] [Nonempty J] in
theorem signed_eq (fit : 6*k≤N) (σ : Equiv.Perm (Fin N)) (marks : Fin k→PairRounding.Option J) (q : Q) :
    (∑ i, draw e (score S c) (some q) (split (project (BlockSpread.actual fit i) σ)) (marks i)) =
      signed e S c fit σ marks q := by
  simp only [draw,score,signed,retained,sum_filter]

theorem select (bb : ∀x, |b x|≤1) (large : 8≤N) (fit : 6*k≤N) (m : Option Q→ℕ)
    (slack : ∀ q, 33*Fintype.card (Option Q)*(k:ℚ)≤(m q:ℚ)^2) (min_ : ∀ q, 2≤m q)
    (mass : (1/2:ℚ)*k+3*m none ≤ k*(fraction S)^2)
    (signal : ∀ q, 4*(m (some q):ℚ) ≤ k*(fraction S)^2 *
      |mean (fun x:S=>b x*PairBias.centered (fun y:S=>c q y.val) x)|) :
    ∃ σ : Equiv.Perm (Fin N), ∃ marks : Fin k→PairRounding.Option J,
      k ≤ 2*(retained e S fit σ marks).card ∧ ∀ q, (m (some q):ℚ)≤|signed e S c fit σ marks q| := by
  obtain ⟨σ,marks,h⟩ := simultaneous e (mask S b) (score S c) (bias_cap S b bb) (limit S c) large fit m slack min_
  obtain ⟨size,each⟩ := estimators S b c
  refine ⟨σ,marks,?_,fun q=>?_⟩
  · have r := (abs_le.mp (h none)).1
    rw [tally,size] at r
    exact_mod_cast (show (k:ℚ) ≤ 2*(retained e S fit σ marks).card by linarith)
  · have eq := h (some q)
    rw [signed_eq,each] at eq
    let val := mean (fun x:S=>b x*PairBias.centered (fun y:S=>c q y.val) x)
    let D := signed e S c fit σ marks q
    let T := (k:ℚ)*(fraction S)^2*val
    have error : |D-T|≤3*m (some q) := by simpa only [D,T,val,mul_assoc] using eq
    have tri : |T|≤|D|+|D-T| := calc
      _ = |D-(D-T)| := by ring_nf
      _ ≤ _ := abs_sub .. 
    have budget : 4*(m (some q):ℚ)≤|T| := by
      simpa only [T,val,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) k),abs_of_nonneg (sq_nonneg (fraction S))] using signal q
    change _ ≤ |D|
    linarith only [error,tri,budget]

#print axioms estimators
#print axioms tally
#print axioms select

end Paper7.PermissionRetainedQuads
