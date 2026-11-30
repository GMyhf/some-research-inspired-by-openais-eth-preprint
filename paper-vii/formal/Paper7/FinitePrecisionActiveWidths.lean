import Paper7.FinitePrecisionPathPrices
import Paper7.FinitePrecisionEffective

/-! Exact active working width. A semantic constant can always be
replaced by its public literal before tracing a width lower bound. -/

namespace Paper7.FinitePrecision

variable {ι:Type*} {side:ι→ℕ}

abbrev Fee (side:ι→ℕ) := (w:ℕ)→(Box side→Word w)→Prop

inductive Limited (side:ι→ℕ) (fee:Fee side) : ℕ→(w:ℕ)→(Box side→Word w)→Prop
  | input (d w:ℕ) (i:ι) (ok:fee w (fun x=>(x i).val)) : Limited side fee d w (fun x=>(x i).val)
  | constant (d w:ℕ) (z:ℤ) (ok:fee w (fun _=>(z:Word w))) : Limited side fee d w (fun _=>(z:Word w))
  | add {d w f g} : Limited side fee d w f→Limited side fee d w g→
      fee w (fun x=>f x+g x)→Limited side fee d w (fun x=>f x+g x)
  | sub {d w f g} : Limited side fee d w f→Limited side fee d w g→
      fee w (fun x=>f x-g x)→Limited side fee d w (fun x=>f x-g x)
  | mul {d w f g} : Limited side fee d w f→Limited side fee d w g→
      fee w (fun x=>f x*g x)→Limited side fee d w (fun x=>f x*g x)
  | reciprocal {d w f g} : Limited side fee d w f→(∀x,f x*g x=1)→fee w g→Limited side fee d w g
  | project {d w v f} (h:v≤w) : Limited side fee d w f→
      fee v (fun x=>narrow h (f x))→Limited side fee d v (fun x=>narrow h (f x))
  | divide {d w a f} : Limited side fee d (a+w) f→(∀x,2^a∣(f x).val)→
      fee w (fun x=>publicShift w a (f x))→Limited side fee (d+1) w (fun x=>publicShift w a (f x))
  | delay {d w f} : Limited side fee d w f→Limited side fee (d+1) w f

def strictWidth (M:ℕ) : Fee side := fun w _=>w≤M
def constantTable {w:ℕ} (f:Box side→Word w) := ∃z:Word w,∀x,f x=z
def activeWidth (M:ℕ) : Fee side := fun w f=>w≤M ∨ constantTable f

theorem Limited.checked {fee:Fee side} {d w f} (h:Limited side fee d w f) : fee w f := by
  induction h <;> assumption

theorem relax_fee {fee₁ fee₂:Fee side} (h:∀w f,fee₁ w f→fee₂ w f) {d w f}
    (g:Limited side fee₁ d w f) : Limited side fee₂ d w f := by
  induction g with
  | input d w i ok=>exact .input d w i (h _ _ ok)
  | constant d w z ok=>exact .constant d w z (h _ _ ok)
  | add _ _ ok a b=>exact .add a b (h _ _ ok)
  | sub _ _ ok a b=>exact .sub a b (h _ _ ok)
  | mul _ _ ok a b=>exact .mul a b (h _ _ ok)
  | reciprocal _ legal ok a=>exact .reciprocal a legal (h _ _ ok)
  | project hw _ ok a=>exact .project hw a (h _ _ ok)
  | divide _ legal ok a=>exact .divide a legal (h _ _ ok)
  | delay _ a=>exact .delay a

private theorem literal {d w M} {f:Box side→Word w} (h:constantTable f) (hw:w≤M) :
    Limited side (strictWidth M) d w f := by
  obtain ⟨z,hz⟩:=h
  convert Limited.constant (side:=side) (fee:=strictWidth M) d w (z.val:ℤ) hw using 1
  funext x;simp [hz x]

theorem replace_constants {d w M} {f:Box side→Word w} (g:Limited side (activeWidth M) d w f)
    (hw:w≤M) : Limited side (strictWidth M) d w f := by
  induction g with
  | input d w i _=>exact .input d w i hw
  | constant d w z _=>exact .constant d w z hw
  | add _ _ _ a b=>exact .add (a hw) (b hw) hw
  | sub _ _ _ a b=>exact .sub (a hw) (b hw) hw
  | mul _ _ _ a b=>exact .mul (a hw) (b hw) hw
  | reciprocal _ legal _ a=>exact .reciprocal (a hw) legal hw
  | project h g _ a=>
    rcases g.checked with hprev|⟨z,hz⟩
    · exact .project h (a hprev) hw
    · exact literal ⟨_,fun x=>congrArg (narrow h) (hz x)⟩ hw
  | @divide d w a f g legal _ ih=>
    rcases g.checked with hprev|⟨z,hz⟩
    · exact .divide (ih hprev) legal hw
    · exact literal ⟨_,fun x=>congrArg (publicShift w a) (hz x)⟩ hw
  | delay _ ih=>exact .delay (ih hw)

theorem narrow_trans {k v w} (h:k≤v) (g:v≤w) (x:Word w) :
    narrow h (narrow g x)=narrow (h.trans g) x := by
  rw [←ZMod.natCast_zmod_val x];simp only [map_natCast]

theorem narrow_self (w:ℕ) (x:Word w) : narrow le_rfl x=x := by
  rw [EffectivePrecision.narrow_val,ZMod.natCast_zmod_val]

theorem trim_staged {cap w f} (g:Staged side cap w f) {k M} (hk:k≤w) (hm:k+cap.sum≤M) :
    Limited side (strictWidth M) cap.length k (fun x=>narrow hk (f x)) := by
  induction g generalizing k with
  | input caps w i=>simpa only [map_natCast] using Limited.input (side:=side) (fee:=strictWidth M) caps.length k i (show k≤M by omega)
  | constant caps w z=>simpa only [map_intCast] using Limited.constant (side:=side) (fee:=strictWidth M) caps.length k z (show k≤M by omega)
  | add _ _ a b=>simpa only [map_add] using (a hk hm).add (b hk hm) (show k≤M by omega)
  | sub _ _ a b=>simpa only [map_sub] using (a hk hm).sub (b hk hm) (show k≤M by omega)
  | mul _ _ a b=>simpa only [map_mul] using (a hk hm).mul (b hk hm) (show k≤M by omega)
  | reciprocal _ legal ih=>
    refine .reciprocal (ih hk hm) (fun x=>?_) (show k≤M by omega)
    rw [←map_mul,legal,map_one]
  | project h _ ih=>simpa only [narrow_trans] using ih (hk.trans h) hm
  | carry a _ ih=>
    apply Limited.delay
    apply ih hk
    simp only [List.sum_cons] at hm;omega
  | @divide cap a b w f hb _ legal ih=>
    simp only [List.sum_cons] at hm
    have hh (x:Box side) : 2^b∣(narrow (Nat.add_le_add_left hk b) (f x)).val := by
      rw [EffectivePrecision.narrow_val,ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (Nat.le_add_right b k))).mpr (legal x)
    simpa only [EffectivePrecision.narrow_shift] using
      (ih (Nat.add_le_add_left hk b) (by omega)).divide hh (show k≤M by omega)

theorem limited_profile {M d w f} (g:Limited side (strictWidth M) d w f) :
    ∃p,ProfileGate side p w f ∧ ∀s∈p,s.length≤d ∧ w+s.sum≤M := by
  induction g with
  | input d w i h=>exact ⟨[[]],.input w i,fun s hs=>by change w≤M at h;simp [List.mem_singleton.mp hs,h]⟩
  | constant d w z h=>exact ⟨[[]],.constant w z,fun s hs=>by change w≤M at h;simp [List.mem_singleton.mp hs,h]⟩
  | add _ _ _ a b | sub _ _ _ a b | mul _ _ _ a b=>
    obtain ⟨l,hl,pl⟩:=a
    obtain ⟨r,hr,pr⟩:=b
    refine ⟨l++r,?_,fun s hs=>(List.mem_append.mp hs).elim (pl s) (pr s)⟩
    first | exact hl.add hr | exact hl.sub hr | exact hl.mul hr
  | reciprocal _ h _ a=>obtain ⟨p,hp,pp⟩:=a;exact ⟨p,hp.reciprocal h,pp⟩
  | project h _ _ a=>
    obtain ⟨p,hp,pp⟩:=a
    exact ⟨p,hp.project h,fun s hs=>⟨(pp s hs).1,(Nat.add_le_add_right h _).trans (pp s hs).2⟩⟩
  | @divide d w a f _ h _ ih=>
    obtain ⟨p,hp,pp⟩:=ih
    refine ⟨_,hp.divide h,fun s hs=>?_⟩
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
    obtain ⟨hl,hw⟩:=pp t ht
    simp only [List.length_cons,List.sum_cons];omega
  | delay _ ih=>
    obtain ⟨p,hp,pp⟩:=ih
    exact ⟨p,hp,fun s hs=>⟨(pp s hs).1.step,(pp s hs).2⟩⟩

variable [Fintype ι] [DecidableEq ι]

theorem least_active_width {d:ℕ} (hd:0<d) (w:ℕ) (f:Box side→Word w) :
    let b:=precisionDepth w f
    IsLeast {M|w≤M ∧ Limited side (activeWidth M) d w f} (w+optimalLoss d (b/d) (b%d)) := by
  dsimp only
  let b:=precisionDepth w f
  obtain ⟨hs,hlen,hloss,_,_⟩:=sharp_phase_prices hd w f
  constructor
  · refine ⟨Nat.le_add_right ..,?_⟩
    apply relax_fee (fee₁:=strictWidth _) (fun _ _ h=>Or.inl h)
    have h:=trim_staged hs (le_refl w) (M:=w+optimalLoss d (b/d) (b%d)) (by rw [hloss])
    simpa only [narrow_self,hlen] using h
  · rintro M ⟨hw,hg⟩
    obtain ⟨p,hp,hh⟩:=limited_profile (replace_constants hg hw)
    obtain ⟨s,hs,eg⟩:=maximal_weight_path hp
    have hb : b≤depthOfSchedule s := (precisionDepth_le_iff _ _ _).mpr (pathGate_local eg)
    obtain ⟨hl,hm⟩:=hh s hs
    obtain ⟨hmin,_⟩:=lower_balanced_caps (q:=b/d) hd (Nat.mod_lt b hd) s hl (by
      rw [Nat.div_add_mod];exact hb)
    exact (Nat.add_le_add_left hmin w).trans hm

#print axioms replace_constants
#print axioms trim_staged
#print axioms least_active_width

end Paper7.FinitePrecision
