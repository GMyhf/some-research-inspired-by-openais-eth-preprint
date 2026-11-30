import SharpFlowerMixedPolynomial
import SharpFlowerScanStep

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

def ScanStep.footprint {k : ℕ} (s : ScanStep k) : ℕ :=
  (false::s.state).length+(mixedResult k s.r.entry).length+s.r.input.length+s.r.entry.2.input.length+2

/-- Real rank-to-mask, mixed-gap selection, and cursor update. Both time
and actual occupied tape stay below a polynomial in the summed wire sizes.
The later counted sweep bounds all those wire sizes by its real fields. -/
theorem actual_scan_step_poly (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ s : ScanStep k,
    ∃ t≤C*s.footprint^e, ∃ W≤C*s.footprint^e,
      FileCall.Returns Z o (Fields.word (false::s.state)) (Fields.word s.after_) t W := by
  obtain ⟨D,A,a,B,b,C,c,mixed⟩ := actual_mixed_first_min_poly k
  obtain ⟨P,p,R,r,pre⟩ := forward (from_rank_printer k) D.device D.out
  obtain ⟨Z,o,S,d,run_⟩ := callback (scan_request k) (scan_after k) P p
  let e := a+b+c+r+d
  refine ⟨Z,o,S+R+A+B+C+2,e,?_⟩
  intro x
  let F := x.footprint
  let K := S*((false::x.state).length+(mixedResult k x.r.entry).length+1)^d
  let L := R*(x.r.input.length+1)^r
  let U := A*(x.r.entry.2.input.length+1)^a
  let V := B*(x.r.entry.2.input.length+1)^b
  let Q := C*(x.r.entry.2.input.length+2)^c
  obtain ⟨t,ht,W,hW,ans⟩ := mixed x.r.entry
  obtain ⟨u,hu,ans'⟩ := pre x.r (Fields.word (mixedResult k x.r.entry)) t W ans
  obtain ⟨v,hv,ret⟩ := run_ x u _ ans'
  have hb {x_ e_ : ℕ} (small : x_≤F) (power : e_≤e) : x_^e_≤F^e := by
    have pos : 0<F := by unfold F ScanStep.footprint;omega
    exact (Nat.pow_le_pow_left small _).trans (Nat.pow_le_pow_right pos power)
  have kB : K≤S*F^e := Nat.mul_le_mul_left _ (hb (by unfold F ScanStep.footprint;omega) (by dsimp [e];omega))
  have lB : L≤R*F^e := Nat.mul_le_mul_left _ (hb (by unfold F ScanStep.footprint;omega) (by dsimp [e];omega))
  have uB : U≤A*F^e := Nat.mul_le_mul_left _ (hb (by unfold F ScanStep.footprint;omega) (by dsimp [e];omega))
  have vB : V≤B*F^e := Nat.mul_le_mul_left _ (hb (by unfold F ScanStep.footprint;omega) (by dsimp [e];omega))
  have qB : Q≤C*F^e := Nat.mul_le_mul_left _ (hb (by unfold F ScanStep.footprint;omega) (by dsimp [e];omega))
  have c2 : (2:ℕ)≤2*F^e := by
    have pos : 0<F := by unfold F ScanStep.footprint;omega
    have p := pow_pos pos e
    omega
  have budget : K+L+U+V+Q+2≤(S+R+A+B+C+2)*F^e := by
    simp only [Nat.add_mul]
    omega
  change t≤U+1+V+Q at ht
  change W≤U+V+Q at hW
  change u≤L+1+t at hu
  change v≤K+u at hv
  refine ⟨v,?_,K+max L W,?_,ret⟩
  · change v≤(S+R+A+B+C+2)*F^e
    omega
  · change K+max L W≤(S+R+A+B+C+2)*F^e
    have hm : max L W≤L+U+V+Q := max_le (by omega) (by omega)
    omega

#print axioms actual_scan_step_poly
end ETHSharpOuter.SparseDfs.Flower

