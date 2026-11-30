import T2LeftNeutralPadRetained
import Paper7.NativeDfsFileBounds
import NativeModeRetainedActualCallback

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive PermissionCoordinateInput
open NativeDfsActive.History (declarationSize manuscriptSize maximum)
open NativeBucket.Width.NativeModeMetadata
open NativeDfsControl CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsActive.Storage (Small)
open NativeDfsControl.Files

/-- The five unary fields and actual descriptor of the bare physical
D1 input are measured jointly, without rebuilding the seven-field file. -/
theorem bare_fields_size (a : NativeDfsActive.History.Raw.Input) :
    manuscriptSize a.g + a.g.p ≤ a.source.length := by
  change a.g.E+a.g.ell+(a.g.V+a.g.H+a.g.descriptor.length)+a.g.p ≤
    (pair (pair (tally a.g.E) (pair (tally a.g.V) (pair (tally a.g.H)
      (pair (tally a.g.p) (pair (tally a.g.ell) [])))))
      (pair a.g.graph.raw a.g.descriptor)).length
  simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_nil]
  omega

theorem bare_local_input_cap (a : NativeDfsActive.History.Raw.Input) :
    NativeVertexCall.inputCap a.g ≤ 80*(a.source.length+1) := by
  have h := bare_fields_size a
  unfold manuscriptSize declarationSize at h
  unfold NativeVertexCall.inputCap OriginalGraph.width
    NativeDfsNetwork.Directory.Creation.originWidth NativeDfsNetwork.Directory.charge
  omega

theorem bare_jet_reply_size (a : NativeDfsActive.History.Raw.Input)
    (v : Jet a.g.p a.g.ell) :
    (words a.g.p a.g.ell (finiteReads a.g.p a.g.ell v)).length ≤ a.source.length^2 := by
  have h := bare_fields_size a
  unfold manuscriptSize declarationSize at h
  rw [Paper7.PermissionCoordinateInput.bytes, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem retained_frame_physical_sizes (u : RetainedPrecisionInput) :
    u.run.padded.graph.E+u.run.padded.graph.ell+declarationSize u.run.padded.graph ≤ u.frame.length ∧
    NativeVertexCall.inputCap u.run.padded.graph ≤ 80*(u.frame.length+1) ∧
    u.run.result.length ≤ u.frame.length^2 := by
  have h := bare_fields_size u.run.raw
  refine ⟨?_,bare_local_input_cap u.run.raw,?_⟩
  · exact (Nat.le_add_right _ _).trans h
  · exact bare_jet_reply_size u.run.raw (localJob u.run.a.graph u.run.a.localEval).original

/-- Computes.size_bound charges the frame to an actual ordinary
compiler, not to a free descriptor or to only its abstract graph size.
The literal source and full reply are included in the same polynomial envelope. -/
theorem retained_compiler_physical_sizes
    (build : Computes RetainedPrecisionInput.source RetainedPrecisionInput.frame) :
    let N := fun u : RetainedPrecisionInput => u.source.length
    Small N (fun u => u.source.length) ∧
    Small N (fun u => u.frame.length) ∧
    Small N (fun u => manuscriptSize u.run.padded.graph) ∧
    Small N (fun u => NativeVertexCall.inputCap u.run.padded.graph) ∧
    Small N (fun u => u.run.result.length) := by
  let N := fun u : RetainedPrecisionInput => u.source.length
  have frame : Small N (fun u => u.frame.length) := build.size_bound
  exact ⟨Small.same N,frame,
    frame.of_le (fun u => (retained_frame_physical_sizes u).1),
    (frame.polynomial 80 1).of_le (fun u => by
      simpa only [pow_one] using (retained_frame_physical_sizes u).2.1),
    (frame.mul frame).of_le (fun u => by
      simpa only [pow_two] using (retained_frame_physical_sizes u).2.2)⟩

#print axioms bare_fields_size
#print axioms bare_local_input_cap
#print axioms bare_jet_reply_size
#print axioms retained_frame_physical_sizes
#print axioms retained_compiler_physical_sizes


/-- Uses the exact cost expression of the already chosen charged
scalar callback, for any values of that callback's constants. No
alternate existential machine is selected by this arithmetic lemma. -/
theorem retained_scalar_cost_envelope
    (A e K B b C f Q r : Nat) :
    ∃ H z : Nat, ∀ (u : RetainedPrecisionInput) (k L : Nat) (F : ℝ),
      let g := u.run.padded.graph
      let P := A*(manuscriptSize g+1)^e
      let U := B*(NativeVertexCall.inputCap g+1)^b
      let G := C*(u.source.length+1)^f
      let W := Q*(u.source.length+u.reply.word.length+1)^r
      let R := H*(u.source.length+1)^z
      CircuitBlocks.fee g.E (maximum g) ≤ F →
      (W:ℝ)+((G:ℝ)+1+(P:ℝ)*(((2^(max (L*k) 1)+1)*U:Nat)+1:ℝ)*
        (2:ℝ)^((K:ℝ)*CircuitBlocks.fee g.E (maximum g)))
          ≤ (R:ℝ)*((2^(max (L*k) 1)+1:Nat):ℝ)*(2:ℝ)^((K:ℝ)*F) ∧
      W+max G (P+4096*U)≤R := by
  let N := fun u : RetainedPrecisionInput => u.source.length
  let net := fun u : RetainedPrecisionInput => u.run.padded.graph
  let P := fun u => A*(manuscriptSize (net u)+1)^e
  let U := fun u => B*(NativeVertexCall.inputCap (net u)+1)^b
  let G := fun u => C*(N u+1)^f
  let reply := fun u : RetainedPrecisionInput => u.reply.word.length
  let W := fun u => Q*(N u+reply u+1)^r
  obtain ⟨literal,_,m,cap,ret⟩ := retained_compiler_physical_sizes
    SharpETH.Compact.NeutralPadding.actual_padded_mode_raw_frame
  have p : Small N P := m.polynomial A e
  have ucap : Small N U := cap.polynomial B b
  have gcap : Small N G := literal.polynomial C f
  have rcap : Small N reply := ret.of_le (fun u=>by
    change u.reply.word.length≤u.run.result.length
    exact (congrArg List.length (precision_run_result u.a u.positive u.prec).symm).le)
  have wcap : Small N W := (literal.add rcap).polynomial Q r
  let T := fun u => W u+G u+1+P u*(U u+1)
  let S := fun u => W u+G u+(P u+4096*U u)
  have tcap : Small N T := ((wcap.add gcap).add (Small.const N 1)).add
    (p.mul (ucap.add (Small.const N 1)))
  have scap : Small N S := (wcap.add gcap).add (p.add ((Small.const N 4096).mul ucap))
  obtain ⟨H,z,hcap⟩ := tcap.add scap
  refine ⟨H,z,?_⟩
  intro u k L F
  dsimp only
  intro fee
  let q : Nat := 2^(max (L*k) 1)+1
  let gain : ℝ := (2:ℝ)^((K:ℝ)*F)
  let base : ℝ := NativeDfsActive.Rate.gain K (net u).E (maximum (net u))
  let R := H*(u.source.length+1)^z
  have size : T u+S u≤R := hcap u
  refine ⟨?_,?_⟩
  · change (W u:ℝ)+((G u:ℝ)+1+(P u:ℝ)*((q*U u:Nat)+1:ℝ)*base)
      ≤ (R:ℝ)*(q:ℝ)*gain
    have unit : 1≤base := NativeDfsActive.Rate.gain_one ..
    have q1 : 1≤q := Nat.succ_le_succ (Nat.zero_le _)
    have q1R : (1:ℝ)≤q := by exact_mod_cast q1
    have bnd : base≤gain := by
      unfold base NativeDfsActive.Rate.gain gain
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg _))
    have fat : (1:ℝ)≤(q:ℝ)*gain :=
      one_le_mul_of_one_le_of_one_le q1R (unit.trans bnd)
    have step : ((q*U u:Nat)+1:ℝ) ≤ (q:ℝ)*((U u:ℝ)+1) := by
      push_cast
      rw [mul_add,mul_one]
      exact add_le_add_left q1R _
    have first := le_mul_of_one_le_right
      (show 0≤(W u:ℝ)+(G u:ℝ)+1 by positivity) fat
    have next := mul_le_mul
      (mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (P u))) bnd
      (zero_le_one.trans unit) (by positivity : 0≤(P u:ℝ)*((q:ℝ)*((U u:ℝ)+1)))
    have tsize : (T u:ℝ)≤R := by exact_mod_cast (show T u≤R by omega)
    calc
      _ = ((W u:ℝ)+(G u:ℝ)+1)+(P u:ℝ)*((q*U u:Nat)+1:ℝ)*base := by ring
      _ ≤ ((W u:ℝ)+(G u:ℝ)+1)*((q:ℝ)*gain)+
          (P u:ℝ)*((q:ℝ)*((U u:ℝ)+1))*gain := add_le_add first next
      _ = (T u:ℝ)*((q:ℝ)*gain) := by unfold T; push_cast; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right tsize (zero_le_one.trans fat)
  · change W u+max (G u) (P u+4096*U u)≤R
    have hs : S u≤R := (Nat.le_add_left ..).trans size
    have hmax : max (G u) (P u+4096*U u)≤G u+(P u+4096*U u) := by
      apply max_le <;> omega
    exact (Nat.add_le_add_left hmax _).trans (by unfold S at hs; omega)

#print axioms retained_scalar_cost_envelope
end SharpETH.Compact.NeutralPadding