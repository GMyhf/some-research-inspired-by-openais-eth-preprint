import PhysicalGreedyStep
import Paper7.NativeDfsStateOriginal

namespace ETHSharpOuter.PhysicalGreedy
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)

private theorem controller (A : Decider) (a : Fin A.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ K h : ℕ,
      ∀ n (states : ℕ → Word) (T W : ℕ → ℕ) (bit : ℕ → Bool),
      bit 0 = false → bit n = true →
      (∀ j<n, bit j = false ∧ ∃ t ≤ T j,
        FileCall.Returns A a (Fields.word (false::states j)) (Fields.word (bit (j+1)::states (j+1))) t (W j)) →
      let fixed := K*((states 0).length+(states n).length+1)^h
      ∃ u ≤ fixed + spent states T n,
        FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (states n)) u
          (max fixed (spaceAt states W n)) := by
  obtain ⟨Z,o,K,h,outer⟩ := original A a
  refine ⟨Z,o,K,h,?_⟩
  intro n states T W bit h0 hn legal
  classical
  let t (j : ℕ) := if hj : j<n then (legal j hj).2.choose else 0
  have runs : Runs A a n states t W bit := by
    refine ⟨h0,hn,?_⟩
    intro j hj
    exact ⟨(legal j hj).1,by simpa only [t,dif_pos hj] using (legal j hj).2.choose_spec.2⟩
  obtain ⟨u,hu,out⟩ := outer n states t W bit runs
  exact ⟨u,hu.trans (Nat.add_le_add_left
    (spent_mono n (fun j hj=>by simpa only [t,dif_pos hj] using (legal j hj).2.choose_spec.1)) _),out⟩

def bestAfter (score : ℕ → ℕ) (top : ℕ) : ℕ → ℕ×ℕ
  | 0 => (0,top)
  | j+1 =>
      let old := bestAfter score top j
      if score j < old.2 then (j,score j) else old

theorem best_value_le (score : ℕ → ℕ) (top j k : ℕ) (hk : k<j) :
    (bestAfter score top j).2 ≤ score k := by
  induction j with
  | zero => omega
  | succ j ih =>
      by_cases e : k=j
      · subst k
        by_cases q : score j < (bestAfter score top j).2
        · simp [bestAfter,q]
        · simpa [bestAfter,q] using Nat.le_of_not_gt q
      · have h := ih (by omega)
        by_cases q : score j < (bestAfter score top j).2
        · simp only [bestAfter,q,if_pos]
          omega
        · simpa [bestAfter,q] using h

theorem best_rank_fit (score : ℕ → ℕ) (top j : ℕ) :
    (bestAfter score top j).1 < max 1 j := by
  induction j with
  | zero => simp [bestAfter]
  | succ j ih =>
      by_cases q : score j < (bestAfter score top j).2
      · simp only [bestAfter,q,if_pos]
        omega
      · simp only [bestAfter,q,if_false]
        omega

theorem best_count_fit (score : ℕ → ℕ) (top j : ℕ) : (bestAfter score top j).2 ≤ top := by
  induction j with
  | zero => simp [bestAfter]
  | succ j ih =>
      by_cases q : score j < (bestAfter score top j).2
      · simp only [bestAfter,q,if_pos]
        omega
      · simpa [bestAfter,q] using ih

theorem best_satisfies (score : ℕ → ℕ) (top n : ℕ) (hn : 0<n) (h0 : score 0<top) :
    (bestAfter score top n).2 = score (bestAfter score top n).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : score n < (bestAfter score top n).2
    · rw [bestAfter,if_pos q]
    · rw [bestAfter,if_neg q]
      cases n with
      | zero => exact (q h0).elim
      | succ n => exact ih (by omega)
def render (rw cw limit : ℕ) (body : Word) (score : ℕ → ℕ) (top j : ℕ) : Bank :=
  ⟨mask rw j,mask rw (bestAfter score top j).1,mask cw (bestAfter score top j).2,
    pair (mask rw limit) body⟩

private theorem pair_len (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem render_length (rw cw limit : ℕ) (body : Word) (score : ℕ → ℕ) (top j : ℕ) :
    (render rw cw limit body score top j).encode.length = 6*rw + 2*cw + body.length+4 := by
  simp only [render,Bank.encode,pair_len,size]
  omega
set_option maxHeartbeats 600000 in
/-- A fixed ordinary machine executes exactly the whole score range, carrying
a compact incumbent. Its only parameterized machine call is the actual
score evaluator; no availability of that evaluator is asserted here. -/
theorem actual_ranked_loop (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K h : ℕ,
      ∀ (rw cw limit top : ℕ) (body : Word) (score T W : ℕ → ℕ),
      0<limit → limit<2^rw → top<2^cw → (∀ j<limit,score j<2^cw) →
      (∀ j<limit,
        FileCall.Returns D d (Fields.word (render rw cw limit body score top j).request)
          (Fields.word (mask cw (score j))) (T j) (W j)) →
      let states := fun j => (render rw cw limit body score top j).encode
      let p := fun j => C*((false::states j).length+cw+1)^e
      let fixed := K*((states 0).length+(states limit).length+1)^h
      ∃ u ≤ fixed + spent states (fun j=>p j+T j) limit,
        FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (states limit)) u
          (max fixed (spaceAt states (fun j=>p j+W j) limit)) := by
  obtain ⟨A,a,C,e,step_⟩ := physical_step D d
  obtain ⟨Z,o,K,h,run_⟩ := controller A a
  refine ⟨Z,o,C,e,K,h,?_⟩
  intro rw cw limit top body score T W pos fit topfit scorefit ready
  let states := fun j => (render rw cw limit body score top j).encode
  let p := fun j => C*((false::states j).length+cw+1)^e
  let flag := fun j => decide (limit≤j)
  apply run_ limit states (fun j=>p j+T j) (fun j=>p j+W j) flag
  · simp [flag,show ¬ limit≤0 by omega]
  · simp [flag]
  · intro j hj
    refine ⟨by simp [flag,Nat.not_le.mpr hj],?_⟩
    let s : Live := ⟨rw,cw,j,limit,(bestAfter score top j).1,(bestAfter score top j).2,score j,body,
      hj,fit,(best_rank_fit score top j).trans_le (by omega),
      (best_count_fit score top j).trans_lt topfit,scorefit j hj⟩
    have cur : s.bank = render rw cw limit body score top j := rfl
    have ret := step_ s (T j) (W j) (by simpa only [cur,Live.response,s] using ready j hj)
    have length_ : s.response.length=cw := size cw (score j)
    have b : s.stopped = flag (j+1) := by
      simp only [Live.stopped,s,flag]
      by_cases t : j+1<limit <;> simp [t,show limit≤j+1 ↔ ¬j+1<limit by omega]
    have next : s.nextBank = render rw cw limit body score top (j+1) := by
      by_cases z : score j < (bestAfter score top j).2
      · simp [s,Live.nextBank,Live.bank,render,bestAfter,z,min_eq_left z.le]
      · simp [s,Live.nextBank,Live.bank,render,bestAfter,z,min_eq_right (Nat.le_of_not_gt z)]
    rw [cur,length_,b,next] at ret
    exact ret

#print axioms actual_ranked_loop
end ETHSharpOuter.PhysicalGreedy




