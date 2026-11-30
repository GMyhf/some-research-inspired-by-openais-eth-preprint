import NativeModeReachedSharp
import T2HighReachedPayloadSize
import T2RightReachedModeInput

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace SharpETH.HighLaunch
open Paper7 Filter NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Compact ETHSharpOuter.SparseDfs
open SharpETH.Compact.ModeTraversal (rounded_uniform_charge)
open NativeDfsLeaf.MaskFile (mask)
open scoped Topology

/-- Bounds on the actual raw parity word, not on a separately supplied
residual query or on a particular outcome of the high-mask loop. -/
def RawSharpSyntax (k B c : Nat) (x : BareParityInput) : Prop :=
  x.q.rows.length ≤ 6*x.q.n ∧
  ∃ L : Nat, QuerySyntax x.q k L ∧ L ≤ B*(Nat.clog 2 x.q.n)^c

private theorem high_kernel_digits (w n : Nat) : lowBits w n = mask w n := by
  rw [lowBits_matches_native,mask,Paper7.NativeBinary.low_digits]

/-- One fixed physical count routine, one time budget and one space
budget per original raw word. The numerical budgets are independent of
the selected high assignment and cover every actual request. -/
theorem actual_high_kernel_sharp (k B c : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k, ∃ N : Nat, ∃ E : ℝ,
    ∃ T W : BareParityInput → Nat, ∃ U u V v : Nat,
    20 ≤ N ∧ 0 ≤ E ∧
    (∀ x : BareParityInput, RawSharpSyntax k B c x → N ≤ x.q.n →
      (T x : ℝ) ≤ (U : ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(E*generalScale x.q.n)) ∧
    (∀ x : BareParityInput, W x ≤ V*(x.file.length+1)^v) ∧
    (∀ x : BareParityInput, RawSharpSyntax k B c x → N ≤ x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t ≤ T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery
            (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (NativeSourceCount.sourceCount (x.scoped.launch.modeQuery
              (branchAt x.scoped.launch i))))) t (W x)) := by
  obtain ⟨D,d,A,a,E,he,dense⟩ := actual_reached_dense_sharp k B c
  obtain ⟨H,h,volume⟩ := high_reached_payload_size
  have together := dense.and (eventually_base_bound_general.and (eventually_ge_atTop (20:Nat)))
  obtain ⟨N,threshold⟩ := eventually_atTop.1 together
  let F := A*H^a+1
  let f := h*a
  let R : BareParityInput → Nat := fun x => F*(x.file.length+1)^f
  let T : BareParityInput → Nat := fun x =>
    Nat.ceil ((R x:ℝ)*(2:ℝ)^(E*generalScale x.q.n))
  refine ⟨D,d,N,E,T,R,2*F,f,F,f,(threshold N le_rfl).2.2,he,?_,?_,?_⟩
  · intro x _ hx
    have rpos : 0 < R x := by
      dsimp [R,F]
      exact Nat.mul_pos (by omega) (by positivity)
    have hs : 0 ≤ generalScale x.q.n := by linarith [(threshold x.q.n hx).2.1.1]
    have tbound := rounded_uniform_charge (R x) rpos hs he
    simpa only [T,R,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using tbound
  · intro x
    exact le_rfl
  · intro x hx hn i
    obtain ⟨rows,L,syn,lim⟩ := hx
    let hmask := branchAt x.scoped.launch i
    let q := x.scoped.launch.modeQuery hmask
    let src := pair (tally x.q.n) q.input
    have physical := reached_mode_original_caps x hmask k L syn rows
    have qrows : q.rows.length ≤ 6*x.q.n := physical.2
    have retained : q.n ≤ x.q.n := (reached_mode_retained x hmask).2
    have arity : ∀ j : Fin q.rows.length, ∀ u ∈ q.rows.get j, u.card ≤ k := by
      intro j z hz
      exact physical.1.2 _ (List.get_mem ..) z hz
    obtain ⟨t,ht,ret⟩ := (threshold x.q.n hn).1 x hmask L rfl rows syn lim retained qrows arity
    have payload : src.length+1 ≤ H*(x.file.length+1)^h := volume x hmask
    have radi : A*(src.length+1)^a ≤ R x := by
      calc
        _ ≤ A*(H*(x.file.length+1)^h)^a :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left payload a)
        _ = (A*H^a)*(x.file.length+1)^f := by rw [Nat.mul_pow,pow_mul,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [F]; omega)
    have realRad : (A:ℝ)*((src.length+1:Nat):ℝ)^a ≤ (R x:ℝ) := by exact_mod_cast radi
    have htR : (t:ℝ) ≤ (R x:ℝ)*(2:ℝ)^(E*generalScale x.q.n) :=
      ht.trans (mul_le_mul_of_nonneg_right realRad (by positivity))
    have time : t ≤ T x := by
      have aux := htR.trans (Nat.le_ceil ((R x:ℝ)*(2:ℝ)^(E*generalScale x.q.n)))
      change (t:ℝ) ≤ (T x:ℝ) at aux
      exact_mod_cast aux
    refine ⟨t,time,?_⟩
    rw [high_kernel_digits]
    exact space_mono ret radi

#print axioms RawSharpSyntax
#print axioms actual_high_kernel_sharp
end SharpETH.HighLaunch
