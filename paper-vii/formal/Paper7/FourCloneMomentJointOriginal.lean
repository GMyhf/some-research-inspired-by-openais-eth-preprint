import Paper7.FourCloneMomentJointGain
import Paper7.FourCloneMomentJointWidth
import Paper7.FourCloneMomentCompletedPins

/-! Specialize the charged derivative readouts, denominator and gain to the
same canonical pin addresses and compare to the actual 10M-bit menu. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations
  ProbeDerivative NativeProbes DenseIndexed Joint
open scoped Classical BigOperators Polynomial
set_option maxHeartbeats 130000
attribute [local irreducible] SelectedRecurrence.childNet NativeNetwork.contraction
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (reg:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vi:V≃Fin N) (ei:G≃Fin E) (ex:K≃Fin X)
variable (σ:V→Bool) (big:4≤PermissionSchedule.appendixDepth (inputSize G)) (pairs:twoPins key)
abbrev rationalBoard:=Completed.F G reg σ (form G key reg vi ei ex σ)
abbrev rationalChart:=Completed.O G reg σ (form G key reg vi ei ex σ) (chart_ G key reg vi ei ex σ)
abbrev actualRead (t:Us_ G key reg vi ei ex) (b:ℕ):=
  Joint.output G reg σ (rationalBoard G key reg vi ei ex σ) (rationalChart G key reg vi ei ex σ)
    (tag_ G key reg vi ei ex) (Nat.zero_lt_succ _) (precision G) t.1 t.2.2 b
abbrev computedGain (t:Us_ G key reg vi ei ex) (b:ℕ):=
  let ρ:=fun _:V=>false
  gainCode G reg ρ (rationalBoard G key reg vi ei ex ρ) (rationalChart G key reg vi ei ex ρ)
    (tag_ G key reg vi ei ex) (Nat.zero_lt_succ _) (precision G) t.1 t.2.2 b
include big pairs in
theorem rational_sizes (t:Us_ G key reg vi ei ex) (b:Seats_ G key reg vi ei ex σ t):
    let F:=rationalBoard G key reg vi ei ex σ;let O:=rationalChart G key reg vi ei ex σ
    let s:=tag_ G key reg vi ei ex;let p:=precision G
    (∀g,baseNat G reg σ F O g<2^p) ∧ momentNat G reg σ F O s t.1 t.2.2 b.val<2^p ∧ (Kernel.binomial (k G+1)).natAbs<2^p:=by
  let F:=rationalBoard G key reg vi ei ex σ;let O:=rationalChart G key reg vi ei ex σ
  let s:=tag_ G key reg vi ei ex;let p:=precision G
  let cert:=paper_geometry G key reg vi ei ex σ big pairs
  have lim:=width_ G reg big
  have sm:= (numbers_fee G reg big).1
  let m:=M G;let l:=L G
  have lim':7*m+l*(l.log2+1)<p:=lim
  have baseExp:7*m<p:=by omega
  have bs:∀g,baseNat G reg σ F O g<2^p:=fun g=>(Joint.start G reg σ F O cert.2.2 g).trans_lt (Nat.pow_lt_pow_right (by decide) baseExp)
  have ms:=actual_bits G reg σ F O s (Nat.zero_lt_succ _) cert.2.2 t.1 t.2.2 b.val (pin_location G key reg vi ei ex σ t b).2.2
  exact ⟨bs,ms.2.trans_lt (Nat.pow_lt_pow_right (by decide) lim'),(Kernel.binomial_size _).trans_le (Nat.pow_le_pow_right (by decide) (show 2*l≤p by change l≤m at sm;omega))⟩
include big pairs in
theorem computed_matches (t:Us_ G key reg vi ei ex) (b:Seats_ G key reg vi ei ex σ t):
    let H:=form G key reg vi ei ex σ;let K':=chart_ G key reg vi ei ex σ;let s:=tag_ G key reg vi ei ex
    let live:=Nat.zero_lt_succ (k G);let ord:=origin_ G key reg vi ei ex σ big t b
    let d:=U K'.tiles s live t.1 t.2.2 b.val
    let values:=Completed.file_ G reg σ H K' s live t.1 t.2.2 ord
    ((actualRead G key reg vi ei ex σ t b.val).val:ℤ)=Completed.post G (TenMenu.available G reg big).2.1 d values ∧
    (computedGain G key reg vi ei ex t b.val).val=Completed.backgroundGain G reg σ H K' s live t.1 t.2.2 ord:=by
  let H:=form G key reg vi ei ex σ;let K':=chart_ G key reg vi ei ex σ;let s:=tag_ G key reg vi ei ex
  let F:=rationalBoard G key reg vi ei ex σ;let O:=rationalChart G key reg vi ei ex σ;let ord:=origin_ G key reg vi ei ex σ big t b
  let geo:=paper_geometry G key reg vi ei ex σ big pairs;let tiny:=TenMenu.available G reg big
  let sizes:=rational_sizes G key reg vi ei ex σ big pairs t b
  let pin:=pin_location G key reg vi ei ex σ t b
  have room:1<k G+1:=by rw [depth G big];omega
  have dim:=CNF.schedule G reg big;dsimp only at dim;rw [←depth G big] at dim
  have mpos:0<M G:=by have h:=tiny.1;unfold TenMenu.budget at h;omega
  have full:=Completed.centered G reg σ H K' s (Nat.zero_lt_succ _) room (paperPrint G key reg vi ei ex σ) geo.1 t.1 t.2.2 ord pin.1
    tiny.2.1 (Nat.le_succ _) (TenMenu.separated G tiny.1 tiny.2.2.2) pin.2.2 geo.2.2 dim.1 mpos
  refine ⟨(congrArg (fun x:ℕ=>(x:ℤ)) (output_value G reg σ F O s (Nat.zero_lt_succ _) (paperPrint G key reg vi ei ex σ) geo.1 geo.2.1 _ _ _ _ sizes.1 sizes.2.1 sizes.2.2)).trans full.symm,?_⟩
  let ρ:=fun _:V=>false;let F0:=rationalBoard G key reg vi ei ex ρ;let O0:=rationalChart G key reg vi ei ex ρ
  let geo0:=paper_geometry G key reg vi ei ex ρ big pairs;let sz0:=rational_sizes G key reg vi ei ex ρ big pairs t b
  exact gain_value G reg ρ F0 O0 s (Nat.zero_lt_succ _) (paperPrint G key reg vi ei ex ρ) geo0.1 geo0.2.1 _ _ _ _ sz0.1 sz0.2.2
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.computed_matches
