import Paper7.AlgebraPermissionSparsePhaseProgram

/-! Backward precision for a complete sequence of conditionally selected
quotients. All repeated observations in the same ordinary block are frozen
by one low residue of the attained affine coordinate. -/
namespace Paper7.SparsePhaseProgram
open Finset Polynomial SparseAtlas SparseRadix SparseSchedule SparseTag SparseControlPhase
open FinitePrecision PromisePrecision CorrelatedDegree TruncatedProbeMenu
variable {I S T:Type} [Fintype S] [Nonempty S] [DecidableEq S] {raw:I→S→ℤ} {L:List ℕ} {G:S→Prop} {c w:ℕ}
variable (z:S→Base) (inputs:∀i,∃P:Base[X],∀s,(raw i s:Base)=P.eval (z s))

include inputs in
theorem run_cells {f:S→Word w} (code:Run raw c L G w f) (p:ℕ) (hp:0<p) (controls:c≤p)
    {k:ℕ} (width:k≤w) (budget:k≤p):
    Model (base z c p L) G (fun s=>narrow width (f s)):=by
  induction code generalizing p k with
  | input G w i=>
    apply tagged
    rintro ⟨⟩;obtain ⟨P,hP⟩:=inputs i
    exact ⟨P,fun s _ _=>by change reduce k (P.eval (z s))=narrow width (raw i s:Word w);rw [←hP,map_intCast,map_intCast]⟩
  | constant L G w b=>
    simpa only [map_intCast] using (SparseTag.constant (A:=base z c p L) (G:=G) (b:Base) k)
  | on _ sub ih=>
    apply restrictModel (ih p hp controls width budget)
    exact fun s hs=>⟨(sub s hs).1,congrArg _ (sub s hs).2⟩
  | add _ _ ih jh=>simpa only [map_add] using SparseTag.plus (ih p hp controls width budget) (jh p hp controls width budget)
  | sub _ _ ih jh=>simpa only [map_sub] using SparseTag.minus (ih p hp controls width budget) (jh p hp controls width budget)
  | mul _ _ ih jh=>simpa only [map_mul] using SparseTag.times (ih p hp controls width budget) (jh p hp controls width budget)
  | reciprocal _ leg ih=>
    apply SparseTag.inverse (ih p hp controls width budget)
    exact fun s hs=>by rw [←map_mul,leg s hs,map_one]
  | project cap _ ih=>simpa only [narrow_trans] using ih p hp controls (width.trans cap) budget
  | @«section» L G w h f high hc _ ih=>
    have seen:=ih p hp controls le_rfl (hc.trans controls)
    simp only [narrow_self] at seen
    simpa only [map_natCast] using SparseTag.section_ (w:=k) (SparseControlPhase.stable z c p L) hc seen
  | @select L G w h f hc _ g _ ih jh=>
    have seen:=ih p hp controls le_rfl (hc.trans controls)
    simp only [narrow_self] at seen
    exact SparseTag.branch (SparseControlPhase.stable z c p L) hc seen (fun b s=>narrow width (g b s))
      (fun b=>jh b p hp controls width budget)
  | @keep L G w f a _ ih=>
    apply tagged
    exact keepOn _ hp budget (ih (p+a) (by omega) (by omega) width (by omega))
  | @phase L w a n obs _ b cap f _ leg seen num=>
    apply tagged
    apply conditional _ (SparseControlPhase.stable z c (p+a) L) hp budget width obs _ b cap f _ leg
    · exact fun j=>by simpa only [narrow_self] using seen j (p+a) (by omega) (by omega) le_rfl (by omega)
    · exact fun t=>num t (p+a) (by omega) (by omega) (Nat.add_le_add_left width (b t)) (by have:=cap t;omega)

include inputs in
theorem run_features {p:ℕ} (hp:0<p):
    let W:=max p c
    let A:=base z c W L
    Fintype.card (SparseScalar.Key A (2*p))≤2*p*2^(c*(L.length+1))*bound 2 (W+L.sum) L ∧
    ∀f:S→Word p,Run raw c L (fun _=>True) p f→∃d:SparseScalar.Key A (2*p)→Word p,
      ∀s,f s=∑m,reduce p (SparseScalar.left A _ s m)*d m:=by
  let W:=max p c
  let A:=base z c W L
  refine ⟨(SparseControlled.features (c:=c) (L:=L) z inputs hp).1,?_⟩
  intro f hf
  have cells:=run_cells z inputs hf W (hp.trans_le (le_max_left ..)) (le_max_right ..) le_rfl (le_max_left ..)
  simp only [narrow_self] at cells
  let v:S→Base:=fun s=>(f s).val
  have member:v∈localAlgebra A 2 p:=by
    intro i;obtain ⟨P,hP⟩:=cells i
    refine ⟨P,fun s h=>?_⟩
    apply (reduce_zero_iff p _).mp
    rw [map_sub,hP s trivial h];simp [v]
  have ex:∃d:SparseScalar.Key A (2*p)→Base,∀s,(2:Base)^p∣v s-∑m,SparseScalar.left A _ s m*d m:=by
    simpa only [Fintype.card_fin] using SparseScalar.features binary A hp v member
  obtain ⟨d,hd⟩:=ex
  refine ⟨fun m=>reduce p (d m),?_⟩
  intro s
  have h:=(reduce_zero_iff p _).mpr (hd s)
  simpa [v,map_sum,map_mul,sub_eq_zero] using h

omit [Fintype S] [Nonempty S] [DecidableEq S] in
theorem Run.pull {f:S→Word w} (h:Run raw c L G w f) (r:T→S):
    Run (fun i t=>raw i (r t)) c L (fun t=>G (r t)) w (fun t=>f (r t)):=by
  induction h with
  | input G w i=>exact .input _ _ i
  | constant L G w b=>exact .constant _ _ _ b
  | on _ sub ih=>exact .on ih (fun t=>sub (r t))
  | add _ _ ih jh=>exact .add ih jh
  | sub _ _ ih jh=>exact .sub ih jh
  | mul _ _ ih jh=>exact .mul ih jh
  | reciprocal _ leg ih=>exact .reciprocal ih (fun t=>leg (r t))
  | project small _ ih=>exact .project small ih
  | «section» width seen _ ih=>exact .section width seen ih
  | select small _ g _ ih jh=>exact .select small ih (fun b t=>g b (r t)) jh
  | keep a _ ih=>exact .keep a ih
  | phase obs _ b cap f _ leg seen num=>exact .phase (fun i t=>obs i (r t)) seen b cap (fun j t=>f j (r t)) num (fun t=>leg (r t))

#print axioms run_cells
#print axioms run_features
#print axioms Run.pull
end Paper7.SparsePhaseProgram
