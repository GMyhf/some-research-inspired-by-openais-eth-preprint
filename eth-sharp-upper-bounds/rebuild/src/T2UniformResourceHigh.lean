import HighParityEntry
import T2HighBranchCharge

set_option autoImplicit false
set_option warningAsError true

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Compact SharpETH.Ordinary
open ETHSharpOuter.SparseDfs.Flower.CanonicalIngress (generalScale_nonneg)

/-- The output of the actual measured preprocessing is polynomially bounded
in the real input word size, by the write bound of that same preprocessor. -/
theorem raw_parity_static_poly :
    ∃ A p : Nat, ∀ x : BareParityInput,
      x.scoped.launch.static.length+1 ≤ A*(x.file.length+1)^p := by
  obtain ⟨G,g,E,e,pre⟩ := parity_to_static
  refine ⟨1+E,max 1 e,?_⟩
  intro x
  obtain ⟨t,ht,run⟩ := pre x
  have len := returned_length run
  change x.scoped.launch.static.length ≤ x.file.length+t at len
  let N := x.file.length+1
  have n1 : 1 ≤ N := by dsimp [N]; omega
  have a : N ≤ N^max 1 e := by
    simpa only [pow_one] using Nat.pow_le_pow_right n1 (le_max_left 1 e)
  have b := Nat.mul_le_mul_left E (Nat.pow_le_pow_right n1 (le_max_right 1 e))
  calc
    _ ≤ N+t := by dsimp [N]; omega
    _ ≤ N^max 1 e + E*N^max 1 e := Nat.add_le_add a (ht.trans b)
    _ = _ := by ring

/-- Sharp raw-parity high-variable wrapper. Given actual, uniformly charged
residual returns (no free mode oracle), the same ordinary run returns the
exact source scalar at n+1 bits, with one additive general-scale unit
in the exponent and polynomial visited-tape workspace. -/
theorem raw_parity_of_sharp_mode
    (D : Decider) (d : Fin D.k) (T W : BareParityInput → Nat)
    (c : ℝ) (hc : 0 ≤ c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, 20 ≤ x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, W x ≤ V*(x.file.length+1)^v)
    (kernel : ∀ (x : BareParityInput), 20 ≤ x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t ≤ T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) ((x.scoped.launch).modeQuery
            (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (NativeSourceCount.sourceCount (x.scoped.launch.modeQuery
              (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ A p B q : Nat,
      ∀ x : BareParityInput, 20 ≤ x.q.n →
        ∃ t : Nat, (t:ℝ) ≤ (A:ℝ)*((x.file.length+1:Nat):ℝ)^p*
          (2:ℝ)^((c+1)*generalScale x.q.n) ∧
        FileCall.Returns M o (Fields.word x.file)
          (Fields.word (lowBits (x.q.n+1) (NativeSourceCount.sourceCount x.q)))
          t (B*(x.file.length+1)^q) := by
  obtain ⟨M,o,B,b,A,a,C,k,E,e,run⟩ := from_raw_parity D d
  obtain ⟨J,j,jcap⟩ := raw_parity_static_poly
  let p := max e (max (j*a) (max (j*b) (max (j*k) (max u v))))
  let K := E + A*J^a + B*J^b + C*(3*J)^k + 3
  refine ⟨M,o,2*K+28*U,p,K+16*V,p,?_⟩
  intro x hn
  let X := x.file.length+1
  let Q := x.scoped.launch
  let S := E*X^e
  let R := A*(Q.static.length+1)^a
  let P := B*(Q.static.length+1)^b
  let L := C*(Q.static.length+Q.n+Width Q+1)^k
  have x1 : 1 ≤ X := by dsimp [X]; omega
  have nx : Q.n ≤ Q.static.length := by
    simp [Q,Query.static,exact_pair_length]
    omega
  have wx : Width Q ≤ Q.n := Paper7.NativePhysicalSlots.count (flags Q)
  have pBound (coeff base d : Nat) (h : base ≤ coeff * X^j) (hd : j*d ≤ p) :
      base^d ≤ coeff^d*X^p := by
    calc
      _ ≤ (coeff*X^j)^d := Nat.pow_le_pow_left h d
      _ = coeff^d*X^(j*d) := by rw [mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right x1 hd)
  have static : Q.static.length+1 ≤ J*X^j := jcap x
  have long : Q.static.length+Q.n+Width Q+1 ≤ (3*J)*X^j := by
    calc
      _ ≤ 3*(Q.static.length+1) := by omega
      _ ≤ 3*(J*X^j) := Nat.mul_le_mul_left _ static
      _ = _ := by ring
  have sB : S ≤ E*X^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right x1 (by dsimp [p]; omega))
  have rB : R ≤ (A*J^a)*X^p := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left A (pBound J _ a static (by dsimp [p]; omega))
  have pB : P ≤ (B*J^b)*X^p := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left B (pBound J _ b static (by dsimp [p]; omega))
  have lB : L ≤ (C*(3*J)^k)*X^p := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left C (pBound (3*J) _ k long (by dsimp [p]; omega))
  have tB : (T x:ℝ) ≤ ((U*X^p:Nat):ℝ)*(2:ℝ)^(c*generalScale x.q.n) := by
    have h := Nat.mul_le_mul_left U (Nat.pow_le_pow_right x1 (show u≤p by dsimp [p]; omega))
    exact (tcap x hn).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
  have wB : W x ≤ V*X^p :=
    (wcap x).trans (Nat.mul_le_mul_left V (Nat.pow_le_pow_right x1 (by dsimp [p]; omega)))
  have hpos : 0 < highRoot (Nat.clog 2 x.q.n) := by
    have := Nat.clog_pos (by decide : 1<2) (show 2 ≤ x.q.n by omega)
    simp [highRoot, ne_of_gt this]
  have high : Q.H.card ≤ x.q.n/highRoot (Nat.clog 2 x.q.n) := by
    have h := cutoff_budget x.scoped hpos
    rw [callSites_exact] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have tOver := high_branch_sharp_overhead hn high hc tB (P := P)
  obtain ⟨t,ht,ret⟩ := run x (T x) (W x) (kernel x hn)
  change t ≤ S+R+P+2^Q.H.card*(P+28*T x)+L+3 at ht
  change FileCall.Returns M o _ _ t (max S (max R (max (P+16*W x) L))) at ret
  have small : S+R+L+3 + P ≤ K*X^p := by
    have three : 3 ≤ 3*X^p := Nat.le_mul_of_pos_right 3 (Nat.pow_pos (show 0<X by omega))
    calc
      _ ≤ E*X^p+(A*J^a)*X^p+(C*(3*J)^k)*X^p+3*X^p+(B*J^b)*X^p := by omega
      _ = _ := by dsimp [K]; ring
  have e1 : 1 ≤ (2:ℝ)^((c+1)*generalScale x.q.n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (generalScale_nonneg hn))
  have extras : ((S+R+L+3:Nat):ℝ) ≤ ((S+R+L+3:Nat):ℝ)*(2:ℝ)^((c+1)*generalScale x.q.n) :=
    le_mul_of_one_le_right (by positivity) e1
  have sumB : ((S+R+L+3:Nat):ℝ)+(2*(P:ℝ)+28*((U*X^p:Nat):ℝ)) ≤
      ((2*K+28*U:Nat):ℝ)*(X:ℝ)^p := by
    norm_cast
    calc
      _ ≤ 2*(S+R+L+3+P)+28*(U*X^p) := by omega
      _ ≤ 2*(K*X^p)+28*(U*X^p) := by omega
      _ = _ := by ring
  refine ⟨t,?_,?_⟩
  · have ht' : t ≤ (S+R+L+3)+(P+2^Q.H.card*(P+28*T x)) := by omega
    calc
      (t:ℝ) ≤ _ := Nat.cast_le.mpr ht'
      _ ≤ _ := by push_cast only [Nat.cast_add] at *; exact add_le_add extras tOver
      _ = _ := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right sumB (by positivity)
  · refine space_mono ret ?_
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    all_goals
      have newB : K*X^p+16*(V*X^p) = (K+16*V)*X^p := by ring
      change _ ≤ (K+16*V)*X^p
      rw [←newB]
      omega

#print axioms raw_parity_static_poly
#print axioms raw_parity_of_sharp_mode
end SharpETH.HighLaunch

