import T2UniformResourceHighDomain
import NativeModeAdaptiveCutoff
import T2FinishCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section

namespace SharpETH.HighLaunch
open Paper7 NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Compact SharpETH.Ordinary

/-- Select the fully charged small branch below a fixed verified cutoff and the sharp general
high-variable wrapper on the actual live-query domain above it. There is
one fixed machine, and no dense callbacks are needed below the cutoff. -/
theorem raw_parity_sharp_at_cutoff_on (N : Nat) (minN : 20≤N)
    (D : Decider) (d : Fin D.k) (ok : BareParityInput → Prop) (T W : BareParityInput → Nat)
    (c : ℝ) (hc : 0 ≤ c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, ok x → N ≤ x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, ok x → W x ≤ V*(x.file.length+1)^v)
    (kernel : ∀ (x : BareParityInput), ok x → N ≤ x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t ≤ T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) ((x.scoped.launch).modeQuery
            (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (NativeSourceCount.sourceCount (x.scoped.launch.modeQuery
              (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ M : Routine, ∃ A p B q : Nat, ∀ x : BareParityInput, ok x →
      ∃ t : Nat, (t:ℝ) ≤ (A:ℝ)*((x.file.length+1:Nat):ℝ)^p*
          (2:ℝ)^((c+1)*max 0 (generalScale x.q.n)) ∧
        M.takes x.file (lowBits (x.q.n+1) (NativeSourceCount.sourceCount x.q))
          t (B*(x.file.length+1)^q) := by
  obtain ⟨S,s,A,a,B,b,small⟩ := raw_parity_cutoff_poly_bound N
  let above := fun x : BareParityInput => ok x ∧ N≤x.q.n
  obtain ⟨L,l,C,k,E,e,large⟩ := raw_parity_of_sharp_mode_on D d above T W c hc U u V v
    (fun x hx _=>tcap x hx.1 hx.2) (fun x hx=>wcap x hx.1)
    (fun x hx _=>kernel x hx.1 hx.2)
  let P : Routine := ⟨S,s⟩
  let Q : Routine := ⟨L,l⟩
  obtain ⟨Z,H,h,G,g,go⟩ := raw_parity_dispatch_lt N P Q
  let F := A+C
  let f := max a k
  let J := B+E
  let j := max b e
  refine ⟨Z,H+1+G+F,max h (max g (max 0 f)),H+G+J,max h (max g (max 0 j)),?_⟩
  intro x hx
  let X := x.file.length+1
  let E' := (c+1)*max 0 (generalScale x.q.n)
  let y := lowBits (x.q.n+1) (NativeSourceCount.sourceCount x.q)
  have X1 : 1 ≤ X := by dsimp [X]; omega
  have E0 : 0 ≤ E' := mul_nonneg (by linarith) (le_max_left _ _)
  have one : 1 ≤ (2:ℝ)^E' := Real.one_le_rpow (by norm_num) E0
  have poly (A a B b : Nat) (ab : A≤B) (ab' : a≤b) : A*X^a ≤ B*X^b :=
    Nat.mul_le_mul ab (Nat.pow_le_pow_right X1 ab')
  have mono (A a B b : Nat) (ab : A≤B) (ab' : a≤b) : (A:ℝ)*(X:ℝ)^a ≤ (B:ℝ)*(X:ℝ)^b := by
    exact_mod_cast poly A a B b ab ab'
  have run : ∃ t : Nat, (t:ℝ) ≤ (F:ℝ)*(X:ℝ)^f*(2:ℝ)^E' ∧
      (if x.q.n<N then P else Q).takes x.file y t (J*X^j) := by
    by_cases test : x.q.n<N
    · obtain ⟨t,ht,ret⟩ := small x test
      have raw : (t:ℝ) ≤ (A:ℝ)*(X:ℝ)^a := by exact_mod_cast ht
      have tr := raw.trans (mono _ _ _ _ (Nat.le_add_right A C) (le_max_left a k))
      rw [if_pos test]
      unfold Routine.takes
      exact ⟨t,tr.trans (le_mul_of_one_le_right (by positivity) one),
        space_mono ret (poly _ _ _ _ (Nat.le_add_right B E) (le_max_left b e))⟩

    · have hxN : N≤x.q.n := Nat.le_of_not_gt test
      obtain ⟨t,ht,ret⟩ := large x ⟨hx,hxN⟩ (minN.trans hxN)
      have inc : (2:ℝ)^((c+1)*generalScale x.q.n) ≤ (2:ℝ)^E' :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      rw [if_neg test]
      unfold Routine.takes
      exact ⟨t,ht.trans (mul_le_mul (mono _ _ _ _ (Nat.le_add_left C A) (le_max_right a k))
        inc (by positivity) (by positivity)),
        space_mono ret (poly _ _ _ _ (Nat.le_add_left E B) (le_max_right b e))⟩
  obtain ⟨t,ht,ret⟩ := run
  obtain ⟨z,hz,done_⟩ := go x y t (J*X^j) ret
  have addClock : z ≤ H*X^h+1+G*X^g+0*(X+0)^0+t := by simpa only [Nat.zero_mul,Nat.add_zero] using hz
  obtain ⟨time,space⟩ := t2_finish_charge H h G g 0 0 F f J j X 0 t z (J*X^j)
    (Nat.zero_le _) X1 E' E0 addClock ht le_rfl
  refine ⟨z,?_,?_⟩
  · simpa only [Nat.zero_mul,Nat.add_zero] using time
  · unfold Routine.takes at done_ ⊢
    exact space_mono done_ (by simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using space)

#print axioms raw_parity_sharp_at_cutoff_on
end SharpETH.HighLaunch

