import Paper7.AlgebraPermissionSparseControlPhase

/-! Actual capped finite-word programs with unrestricted repeated low
observations and canonical lifts within each ordinary block. All receiver
columns use one scalar atlas determined only by the attained set. -/
namespace Paper7.SparseControlled
open Finset Polynomial SparseAtlas SparseRadix SparseSchedule SparseTag SparseControlPhase
open FinitePrecision PromisePrecision CorrelatedDegree TruncatedProbeMenu
variable {I S X Y:Type} [Fintype S] [Nonempty S] [DecidableEq S] {raw:I→S→ℤ} {L:List ℕ} {c w:ℕ}
variable (z:S→Base) (inputs:∀i,∃P:Base[X],∀s,(raw i s:Base)=P.eval (z s))

include inputs in
theorem on_cells {f:S→Word w} (code:Controlled raw c L w f) (p:ℕ) (hp:0<p) (controls:c≤p)
    {k:ℕ} (width:k≤w) (budget:k≤p):
    Model (base z c p L) (fun _=>True) (fun s=>narrow width (f s)):=by
  induction code generalizing p k with
  | input w i=>
    apply tagged
    rintro ⟨⟩;obtain ⟨P,hP⟩:=inputs i
    exact ⟨P,fun s _ _=>by change reduce k (P.eval (z s))=narrow width (raw i s:Word w);rw [←hP,map_intCast,map_intCast]⟩
  | constant L w b=>
    simpa only [map_intCast] using (SparseTag.constant (A:=base z c p L) (G:=fun _=>True) (b:Base) k)
  | add _ _ ih jh=>simpa only [map_add] using SparseTag.plus (ih p hp controls width budget) (jh p hp controls width budget)
  | sub _ _ ih jh=>simpa only [map_sub] using SparseTag.minus (ih p hp controls width budget) (jh p hp controls width budget)
  | mul _ _ ih jh=>simpa only [map_mul] using SparseTag.times (ih p hp controls width budget) (jh p hp controls width budget)
  | reciprocal _ leg ih=>
    apply SparseTag.inverse (ih p hp controls width budget)
    exact fun s _=>by rw [←map_mul,leg,map_one]
  | project cap _ ih=>simpa only [narrow_trans] using ih p hp controls (width.trans cap) budget
  | @«section» L w h f high hc _ ih=>
    have seen:=ih p hp controls le_rfl (hc.trans controls)
    simp only [narrow_self] at seen
    simpa only [map_natCast] using SparseTag.section_ (w:=k) (SparseControlPhase.stable z c p L) hc seen
  | @select L w h f hc _ g _ ih jh=>
    have seen:=ih p hp controls le_rfl (hc.trans controls)
    simp only [narrow_self] at seen
    apply SparseTag.branch (SparseControlPhase.stable z c p L) hc seen (fun b s=>narrow width (g b s))
    intro b i;obtain ⟨P,hP⟩:=jh b p hp controls width budget i
    exact ⟨P,fun s _ hi=>hP s trivial hi⟩
  | @keep L w f a _ ih=>
    apply tagged
    apply SparseControlPhase.keep _ hp budget
    exact ih (p+a) (by omega) (by omega) width (by omega)
  | @quotient L w a b f cap _ leg ih=>
    apply tagged
    apply SparseControlPhase.divide _ hp budget cap width f _ leg
    exact ih (p+a) (by omega) (by omega) (Nat.add_le_add_left width b) (by omega)

include inputs in
theorem features {p:ℕ} (hp:0<p):
    let W:=max p c
    let A:=base z c W L
    Fintype.card (SparseScalar.Key A (2*p))≤2*p*2^(c*(L.length+1))*bound 2 (W+L.sum) L ∧
    ∀f:S→Word p,Controlled raw c L p f→∃d:SparseScalar.Key A (2*p)→Word p,
      ∀s,f s=∑m,reduce p (SparseScalar.left A _ s m)*d m:=by
  let W:=max p c
  let A:=base z c W L
  refine ⟨?_,?_⟩
  · have lim:=SparseControlPhase.count z c W (W+L.sum) L le_rfl
    simpa [SparseScalar.Key,A,mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul_left (2*p) lim
  · intro f hf
    have cells:=on_cells z inputs hf W (hp.trans_le (le_max_left ..)) (le_max_right ..) le_rfl (le_max_left ..)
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

#print axioms on_cells
#print axioms features
end Paper7.SparseControlled
