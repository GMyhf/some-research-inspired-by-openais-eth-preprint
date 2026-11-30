import NativeModeModeChargeTransfer
import NativeModeGeneralArithmetic
import T2LeftReachedModeFee
import T2BranchModePayloadSize
import T2ModeMachineWholeRate

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace SharpETH.HighLaunch
open Paper7 Filter NativeDfsControl.Files
open NativeDfsLeaf.MaskFile (mask)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Compact
open SharpETH.Compact.ModeTraversal
open SharpETH.Compact.NeutralPadding
open SharpETH.Compact.NativeSourceCount (sourceCount)
open SharpETH.Compact.NativeBucket.Width.NativeModeMetadata (SourceSyntax)
open scoped Classical Topology

/-- A fixed ordinary residual counter at the actual reached high branch.
The retained width is n, not the possibly smaller residual width. The
polylog term bound is on raw reached rows, and all sources and costs are
the exact verified ones. No program or time budget is selected by a mask. -/
theorem actual_reached_dense_sharp (k B c : Nat) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ U u : Nat, ∃ E : ℝ, 0≤E ∧
      ∀ᶠ n : Nat in atTop, ∀ (x : BareParityInput) (h : x.scoped.high → Bool) (L : Nat),
        x.q.n=n → x.q.rows.length≤6*n → QuerySyntax x.q k L →
        L≤B*(Nat.clog 2 n)^c →
        let q := x.scoped.launch.modeQuery h
        q.n≤n → q.rows.length≤6*n →
        (∀ i : Fin q.rows.length, ∀ f ∈ q.rows.get i, f.card≤k) →
        let src := pair (tally n) q.input
        ∃ t : Nat, (t:ℝ)≤(U:ℝ)*((src.length+1:Nat):ℝ)^u*(2:ℝ)^(E*generalScale n) ∧
          NativeDfsControl.FileCall.Returns Z z (Fields.word src)
            (Fields.word (mask (n+1) (sourceCount q))) t (U*(src.length+1)^u) := by
  obtain ⟨Z,z,cost,I,i,A,e,C,b,D,d,F,f,G,g,O,v,run⟩ :=
    actual_dense_branch_of_uniform_charges k
  obtain ⟨H,hpow,vol⟩ := reached_mode_payload_size k
  obtain ⟨P,p,Ppos,charge⟩ := cost.uniform_charge H hpow k
  let feeC : ℝ := (2*((4+(8*k)*(c+B+3)+2:Nat):ℝ))*Real.sqrt 10
  let enumC : ℝ := ((B:ℝ)*k*2^c+2)
  let E := (cost.K:ℝ)*feeC+enumC
  have E0 : 0≤E := by dsimp [E,feeC,enumC]; positivity
  let tariff : WholeTariff := ⟨I,i,A,e,C,b,D,d,F,f,G,g,O,v⟩
  obtain ⟨U,u,out⟩ := tariff.absorbed H hpow (2*P) p 12 E (by norm_num) E0
  refine ⟨Z,z,U,u,12+E,by positivity,?_⟩
  filter_upwards [eventually_reached_padded_mode_fee k B c,
    eventually_local_enumeration_scale B k c,eventually_base_bound_general,
    eventually_measured_mode_exponent_of_rows k 6 1,
    eventually_ge_atTop (20:Nat)] with n hf he hs hb hn
  intro x h L eq rows syn lim
  dsimp only
  intro retained nrows arity
  let q := x.scoped.launch.modeQuery h
  let a : BranchInput := ⟨n,q,retained⟩
  have pos : 0<a.n := by change 0<n; omega
  let y := exactBranchEval k a pos
  let w := (y.packed k).sweep
  let V := a.file.length+1
  let R := P*V^p
  let s := generalScale n
  let T := Nat.ceil ((R:ℝ)*(2:ℝ)^(E*s))
  have s0 : 0≤s := by dsimp [s]; linarith [hs.1]
  have rp : 0<R := by dsimp [R,V]; exact Nat.mul_pos (by omega) (by positivity)
  have bvol := vol a pos y.semantic
  change (w.fold.state 0).length+2≤H*V^hpow ∧
    ∀ j (hj : j<w.fold.N), (w.entrance j hj).z.env.length+1≤H*V^hpow at bvol
  have callback : ∀ j (hj : j<w.fold.N),
      let visit := w.entrance j hj
      ∀ ok : visit.z.accepts,
        let u := visit.z.u.padInput ok a.n pos
        SourceSyntax u.a k L ∧ cost.time u k L≤T ∧ cost.radius u≤R := by

    intro j hj
    dsimp only
    intro ok
    let visit := w.entrance j hj
    let u := visit.z.u.padInput ok a.n pos
    have u_source : u.a.m.a.q = q := rfl
    have exactSyntax := actual_residual_sourceSyntax x h u.a k L u_source syn
    have gf := hf x h visit.z.u ok pos L eq rfl rfl rfl rows syn lim
    have ub : u.source.length+1≤H*V^hpow := by
      change (w.entrance j hj).z.env.length+1≤H*V^hpow
      exact bvol.2 j hj
    obtain ⟨time,rad⟩ := charge u V L s enumC feeC ub (he L lim) gf
    have paid : cost.time u k L≤(R:ℝ)*(2:ℝ)^(E*s) := by
      simpa only [R,E,Nat.cast_mul,Nat.cast_pow] using time
    have ceiling : (R:ℝ)*(2:ℝ)^(E*s)≤(T:ℝ) :=
      Nat.le_ceil ((R:ℝ)*(2:ℝ)^(E*s))
    have tt : cost.time u k L≤(T:ℝ) := paid.trans ceiling
    exact ⟨exactSyntax,tt,rad⟩
  obtain ⟨t,clock,tape⟩ := run a pos L T R arity callback
  have bits : (w.fold.width:ℝ)≤12*s := by
    have v := hb q.rows.length (by simpa only [pow_one] using nrows)
    have v' : (w.fold.width:ℝ) ≤
       12 * ((n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ))) := by
      norm_num at v
      exact v
    exact v'.trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num))
  have Tr : (T:ℝ) ≤ ((2*P*V^p:Nat):ℝ)*(2:ℝ)^(E*s) := by
    have r := rounded_uniform_charge R rp s0 E0
    dsimp only [T] at r ⊢
    simpa only [R,mul_assoc,Nat.cast_mul,Nat.cast_ofNat] using r
  have Wr : R≤(2*P)*V^p := by
    dsimp only [R]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨tsharp,wsharp⟩ := out a.file.length (w.fold.state 0).length w.fold.width T R s
    s0 bvol.1 bits Tr Wr
  have ctime : t≤tariff.time a.file.length (w.fold.state 0).length w.fold.width T := clock
  change NativeDfsControl.FileCall.Returns Z z (Fields.word a.file)
    (Fields.word (mask (a.n+1) (sourceCount a.q))) t
    (tariff.radius a.file.length (w.fold.state 0).length R) at tape
  refine ⟨t,?_,NativeDfsControl.Files.space_mono tape wsharp⟩

  have ctimeR : (t:ℝ)≤(tariff.time a.file.length (w.fold.state 0).length w.fold.width T:ℝ) := by
    exact_mod_cast ctime
  exact ctimeR.trans
    (by simpa only [Nat.cast_mul,Nat.cast_pow] using tsharp)

#print axioms actual_reached_dense_sharp
end SharpETH.HighLaunch
