import ClauseTannerFirstRank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask takeBit)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy

open Classical in
theorem all_ranks_score (bad : Nat→Bool) (limit : Nat) (pos : 0<limit) :
    (bestAfter (acceptScore bad) 2 limit).2 =
      if ∀ j<limit,bad j=false then 1 else 0 := by
  by_cases h : ∀ j<limit,bad j=false
  · have r := best_rank_fit (acceptScore bad) 2 limit
    rw [max_eq_right pos] at r
    have s0 : acceptScore bad 0 < 2 := by simp [acceptScore,h 0 pos]
    rw [best_satisfies _ _ _ pos s0,if_pos h]
    simp [acceptScore,h _ r]
  · push_neg at h
    obtain ⟨j,hj,hbad⟩ := h
    have badtrue : bad j=true := by cases z:bad j <;> simp [z] at hbad ⊢
    have P := best_value_le (acceptScore bad) 2 limit j hj
    have K : acceptScore bad j=0 := by simp [acceptScore,badtrue]
    rw [K] at P
    rw [Nat.eq_zero_of_le_zero P]
    have neg : ¬∀ i<limit,bad i=false := by intro no; exact hbad (no j hj)
    simp [neg]

structure AllEnd where
  rw : Nat
  limit : Nat
  body : Word
  bad : Nat→Bool
  pos : 0<limit

def AllEnd.wire (s : AllEnd) :=
  (render s.rw 2 s.limit s.body (acceptScore s.bad) 2 s.limit).encode

open Classical in
noncomputable def AllEnd.goodBit (s : AllEnd) : Bool := decide (∀ j<s.limit,s.bad j=false)

open Classical in
theorem actual_reject_extractor :
    Prints AllEnd.wire (fun s=>[s.goodBit]) := by
  have read : Prints AllEnd.wire (fun s=>mask 2 (bestAfter (acceptScore s.bad) 2 s.limit).2) :=
    (copy AllEnd.wire).second.second.first
  have line : Prints AllEnd.wire (fun s=>s.goodBit::[false]) := by
    apply read.congr
    intro s
    by_cases h : ∀ j<s.limit,s.bad j=false
    · have n : (bestAfter (acceptScore s.bad) 2 s.limit).2=1 :=
        (all_ranks_score s.bad s.limit s.pos).trans (if_pos h)
      have g : s.goodBit=true := decide_eq_true h
      rw [n,g]
      decide
    · have n : (bestAfter (acceptScore s.bad) 2 s.limit).2=0 :=
        (all_ranks_score s.bad s.limit s.pos).trans (if_neg h)
      have g : s.goodBit=false := decide_eq_false h
      rw [n,g]
      decide
  exact line.then_ (takeBit AllEnd.goodBit (fun _=>[false]))

open Classical in
/-- Fixed physical universal rank checker assembled from real point calls.
The resulting bit is the computation's own incumbent, not a supplied
truth value. This is the nested scan used for characters/kernel words. -/
theorem actual_universal_rank (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K h L b : Nat,
      ∀ (s : AllEnd) (T W : Nat→Nat),
      s.limit<2^s.rw →
      (∀ j<s.limit,FileCall.Returns D d
        (Fields.word (render s.rw 2 s.limit s.body (acceptScore s.bad) 2 j).request)
        (Fields.word (mask 2 (acceptScore s.bad j))) (T j) (W j)) →
      let states := fun j => (render s.rw 2 s.limit s.body (acceptScore s.bad) 2 j).encode
      let p := fun j => C*((false::states j).length+2+1)^e
      let fixed := K*((states 0).length+(states s.limit).length+1)^h
      let post := L*((states s.limit).length+1)^b
      ∃ u ≤ fixed+spent states (fun j=>p j+T j) s.limit+1+post,
        FileCall.Returns Z o (Fields.word (states 0)) (Fields.word [s.goodBit]) u
          (max (max fixed (spaceAt states (fun j=>p j+W j) s.limit)) post) := by
  obtain ⟨A,a,C,e,K,h,scan⟩ := actual_ranked_loop D d
  obtain ⟨F,f,L,b,printed⟩ := actual_reject_extractor.returns
  refine ⟨call A a F,slot a f,C,e,K,h,L,b,?_⟩
  intro s T W cap provided
  have tests (j : Nat) : acceptScore s.bad j<2^2 := by
    cases d : s.bad j <;> simp [acceptScore,d]
  obtain ⟨x,hx,ran⟩ := scan s.rw 2 s.limit 2 s.body (acceptScore s.bad) T W s.pos cap
    (by decide) (fun j _=>tests j) provided
  obtain ⟨y,hy,tail⟩ := printed s
  change y≤L*(((render s.rw 2 s.limit s.body (acceptScore s.bad) 2 s.limit).encode).length+1)^b at hy
  obtain ⟨u,hu,run_⟩ := FileCall.executed A a F f _ _ _ x y _ _ ran (space_mono tail hy)
  have time : u≤(x+1)+y := by omega
  exact ⟨u,time.trans (Nat.add_le_add (Nat.add_le_add_right hx 1) hy),run_⟩

#print axioms all_ranks_score
#print axioms actual_reject_extractor
#print axioms actual_universal_rank
end SharpETH.GeneralSender.ClauseBank


