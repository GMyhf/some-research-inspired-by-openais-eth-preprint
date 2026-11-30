import Paper7.AlgebraPermissionSparseSchedule
import Paper7.AlgebraDvrVisibility

/-! Actual scalar finite-word programs over a DVR with finite residue field.
A quotient gate consumes one higher-precision word and only a pointwise
divisibility witness on the attained rows. Its resulting lower-precision
word is uniquely determined by the measured numerator. -/
namespace Paper7.SparseDVRProgram
open SmallBall IsDiscreteValuationRing SparseAtlas SparseRadix SparseSchedule
variable {O I S:Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {π:O} (prime:Irreducible π)
abbrev red (p:ℕ):O→+*DVRWord O p:=Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p)

include prime in
theorem congruent (p:ℕ) (x y:O):red p x=red p y ↔ π^p∣x-y:=by
  rw [←word_zero_iff prime, map_sub,sub_eq_zero]

noncomputable def digits:Digits π (IsLocalRing.ResidueField O) where
  repr x:=(IsLocalRing.residue_surjective (R:=O) x).choose
  cover z:=by
    refine ⟨IsLocalRing.residue O z,?_⟩
    rw [←Ideal.mem_span_singleton,←(irreducible_iff_uniformizer π).mp prime,←IsLocalRing.residue_eq_zero_iff,map_sub,
      (IsLocalRing.residue_surjective (R:=O) (IsLocalRing.residue O z)).choose_spec,sub_self]
  separate u v:=by
    intro h
    rw [←Ideal.mem_span_singleton,←(irreducible_iff_uniformizer π).mp prime,←IsLocalRing.residue_eq_zero_iff,map_sub,
      (IsLocalRing.residue_surjective (R:=O) u).choose_spec,(IsLocalRing.residue_surjective (R:=O) v).choose_spec,sub_eq_zero] at h
    exact h

def Legal (b w:ℕ) (x:DVRWord O (b+w)):Prop:=∃t:O,red (b+w) (π^b*t)=x
noncomputable def shift {b w:ℕ} (x:DVRWord O (b+w)) (hx:Legal (π:=π) b w x):DVRWord O w:=red w hx.choose

include prime in
theorem shifted (b w:ℕ) (z:O) (x:DVRWord O (b+w)) (hx:Legal (π:=π) b w x) (h:red (b+w) (π^b*z)=x):
    shift x hx=red w z:=by
  apply (congruent prime w _ _).mpr
  have law:=(congruent prime (b+w) _ _).mp (hx.choose_spec.trans h.symm)
  rw [pow_add,←mul_sub] at law
  exact (mul_dvd_mul_iff_left (pow_ne_zero b prime.ne_zero)).mp law

inductive Program (π:O) (raw:I→S→O):List ℕ→(w:ℕ)→(S→DVRWord O w)→Prop
  | input (i:I) (w:ℕ):Program π raw [] w (fun s=>red w (raw i s))
  | constant (L:List ℕ) (w:ℕ) (x:O):Program π raw L w (fun _=>red w x)
  | add {L w f g}:Program π raw L w f→Program π raw L w g→Program π raw L w (fun s=>f s+g s)
  | sub {L w f g}:Program π raw L w f→Program π raw L w g→Program π raw L w (fun s=>f s-g s)
  | mul {L w f g}:Program π raw L w f→Program π raw L w g→Program π raw L w (fun s=>f s*g s)
  | inverse {L w f g}:Program π raw L w f→(∀s,f s*g s=1)→Program π raw L w g
  | project {L w v f} (cap:v≤w):Program π raw L w f→Program π raw L v (fun s=>SmallBall.truncate cap (f s))
  | keep {L w f} (a:ℕ):Program π raw L w f→Program π raw (a::L) w f
  | quotient {L w a b f} (cap:b≤a):Program π raw L (b+w) f→(law:∀s,Legal (π:=π) b w (f s))→
      Program π raw (a::L) w (fun s=>shift (f s) (law s))

variable [resFinite:Finite (IsLocalRing.ResidueField O)]
include prime resFinite in
theorem sound {raw:I→S→O} {L w f} (h:Program π raw L w f):
    ∃v∈order π raw L,∀s,red w (v s)=f s:=by
  classical
  induction h with
  | input i w=>exact ⟨raw i,Algebra.subset_adjoin (Set.mem_range_self i),fun _=>rfl⟩
  | constant L w x=>exact ⟨_,(order π _ L).algebraMap_mem x,fun _=>rfl⟩
  | add _ _ ih yh=>
    obtain ⟨x,hx,ex⟩:=ih;obtain ⟨y,hy,ey⟩:=yh
    exact ⟨_,(order π _ _).add_mem hx hy,fun s=>(map_add _ (x s) (y s)).trans (congrArg₂ (·+·) (ex s) (ey s))⟩
  | sub _ _ ih yh=>
    obtain ⟨x,hx,ex⟩:=ih;obtain ⟨y,hy,ey⟩:=yh
    exact ⟨_,(order π _ _).sub_mem hx hy,fun s=>(map_sub _ (x s) (y s)).trans (congrArg₂ (·-·) (ex s) (ey s))⟩
  | mul _ _ ih yh=>
    obtain ⟨x,hx,ex⟩:=ih;obtain ⟨y,hy,ey⟩:=yh
    exact ⟨_,(order π _ _).mul_mem hx hy,fun s=>(map_mul _ (x s) (y s)).trans (congrArg₂ (·*·) (ex s) (ey s))⟩
  | @inverse L w f g _ legal ih=>
    obtain ⟨v,hv,ev⟩:=ih
    refine ⟨v^(Fintype.card (DVRWord O w)ˣ-1),(order π _ _).pow_mem hv _,fun s=>?_⟩
    change red w (v s^_)=_
    rw [map_pow,ev];exact FinitePrecision.unit_reciprocal_power _ _ (legal s)
  | project cap _ ih=>
    obtain ⟨v,hv,ev⟩:=ih
    exact ⟨v,hv,fun s=>(congrArg (SmallBall.truncate cap) (ev s))⟩
  | @keep L w f a _ ih=>
    obtain ⟨v,hv,ev⟩:=ih
    exact ⟨v,Algebra.subset_adjoin ((order π raw L).smul_mem hv (π^a)),ev⟩
  | @quotient L w a b f cap _ legal ih=>
    obtain ⟨v,hv,ev⟩:=ih
    have hd (s:S):π^b∣v s:=by
      have h₁:=(congruent prime (b+w) _ _).mp ((ev s).trans (legal s).choose_spec.symm)
      have h₂:=((pow_dvd_pow π (Nat.le_add_right b w)).trans h₁)
      simpa only [sub_add_cancel] using dvd_add h₂ (dvd_mul_right (π^b) (legal s).choose)
    choose t ht using hd
    refine ⟨t,Algebra.subset_adjoin ?_,fun s=>(shifted prime b w (t s) _ (legal s) (by rw [←ht,ev])).symm⟩
    have scaled: (fun s=>π^a*t s)=(π^(a-b)) • v:=by
      funext s;change _=π^(a-b)*v s
      rw [ht,←mul_assoc,←pow_add,Nat.sub_add_cancel cap]
    change (fun s=>π^a*t s)∈order π raw L
    rw [scaled];exact (order π raw L).smul_mem hv _

#print axioms digits
#print axioms shifted
#print axioms sound
end Paper7.SparseDVRProgram
