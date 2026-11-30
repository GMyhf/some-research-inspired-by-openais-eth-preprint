import T2UniformResourceHigh

set_option autoImplicit false
set_option warningAsError true
namespace SharpETH.HighLaunch
open Paper7 NativeDfsControl Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Compact

/-- The two actual disjoint-mask words have the same width as the
original single flag word. Neither can increase the row payload. -/
theorem raw_mask_bytes_bound (q : Query) (h : q.H → Bool) :
    (q.raw h).length+1 ≤ 2*(q.static.length+1) := by
  simp only [Query.raw,Query.static,NativeHighTerm.mask,exact_pair_length,List.length_ofFn]
  omega

/-- All actual residual inputs are uniformly polynomial in the original
raw parity word. This uses the physical emitter of each residual request
and the fixed charge of the actual raw-parity normalization program. -/
theorem high_reached_payload_size :
    ∃ C e : Nat, ∀ (x : BareParityInput) (h : x.scoped.launch.H → Bool),
      (pair (tally x.q.n) ((x.scoped.launch).modeQuery h).input).length+1 ≤
        C*(x.file.length+1)^e := by
  obtain ⟨J,j,staticSize⟩ := raw_parity_static_poly
  obtain ⟨G,g,wordSize⟩ := actual_prepare.size_bound
  refine ⟨G*(2*J)^g+1,j*g,?_⟩
  intro x h
  let q := x.scoped.launch
  let prep : Prep := ⟨q,h⟩
  let X := x.file.length+1
  have x1 : 1 ≤ X := by dsimp [X]; omega
  have mask : (q.raw h).length+1 ≤ (2*J)*X^j := by
    calc
      _ ≤ 2*(q.static.length+1) := raw_mask_bytes_bound q h
      _ ≤ 2*(J*X^j) := Nat.mul_le_mul_left 2 (staticSize x)
      _ = _ := by rw [Nat.mul_assoc]
  have out := wordSize prep
  change (q.request h).length ≤ G*((q.raw h).length+1)^g at out
  have raised : G*((q.raw h).length+1)^g ≤ (G*(2*J)^g)*X^(j*g) := by
    calc
      _ ≤ G*((2*J)*X^j)^g := Nat.mul_le_mul_left G (Nat.pow_le_pow_left mask g)
      _ = _ := by rw [Nat.mul_pow,pow_mul,Nat.mul_assoc]
  change (q.request h).length+1 ≤ _
  have one : 1 ≤ X^(j*g) := Nat.one_le_pow _ _ x1
  calc
    _ ≤ (G*(2*J)^g)*X^(j*g)+X^(j*g) := Nat.add_le_add (out.trans raised) one
    _ = _ := by rw [Nat.add_mul,Nat.one_mul]

#print axioms raw_mask_bytes_bound
#print axioms high_reached_payload_size
end SharpETH.HighLaunch

