import Paper7.GlobalParityOrdinaryProof

/-! Four precomputed queries at the same native address have one-sided
error on an arbitrary original ordinary verifier. All probability is
over the actual two independent finite fair bit vectors in each trial. -/
noncomputable section
namespace Paper7.GlobalParityOrdinary
open GlobalParityBinaryTower GlobalParityCoordinates GlobalParityRawSamples GlobalParityFourTrials GlobalParityDualSampling
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap
open scoped Classical
local instance (i:ℕ):Fintype (RawPair i):=inferInstanceAs (Fintype ((Fin (width i)→Bool)×(Fin (width i)→Bool)))
local instance (i:ℕ):Fintype (Dual (tower i).K):=GlobalParityDualSampling.dualFinite
def trialLevel (w:ℕ):=level (w+1)
def Miss (V:Verifier) (x:Input) (w:ℕ) (t:Fin 4→RawPair (trialLevel w)):Prop:=
  ∀j,answer (S V x w) (sampleEquiv (trialLevel w) (t j))=0
def here (x:Input) (w:ℕ) (r:RawPair (trialLevel w)):SampleInput:=⟨x,w,trialLevel w,r⟩
theorem support_present (V:Verifier) (x:Input) (w:ℕ): (S V x w).Nonempty ↔ ∃u:Fin w→Bool,Accepts V.decider (pair x u):=by
  constructor
  · rintro ⟨i,hi⟩;let u:=(FiniteThreshold.wordEquiv w).symm i
    refine ⟨u,(V.accepts x u).mpr ?_⟩
    exact (Finset.mem_filter.mp hi).2
  · rintro ⟨u,hu⟩;refine ⟨FiniteThreshold.wordEquiv w u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [Equiv.symm_apply_apply];exact (V.accepts x u).mp hu
theorem all_zero (V:Verifier) (x:Input) (w:ℕ) (h:¬∃u:Fin w→Bool,Accepts V.decider (pair x u)):
    ∀r:RawPair (trialLevel w),answer (S V x w) (sampleEquiv _ r)=0:=by
  have empty_:=Finset.not_nonempty_iff_eq_empty.mp (mt (support_present V x w).mp h)
  intro r;rw [empty_,answer,GlobalParityCoordinates.count_];simp
theorem many (V:Verifier) (x:Input) (w:ℕ) (h:∃u:Fin w→Bool,Accepts V.decider (pair x u)):
    2*Fintype.card {f:Fin 4→RawPair (trialLevel w)//Miss V x w f}<Fintype.card (Fin 4→RawPair (trialLevel w)):=by
  let i:=trialLevel w;let X:=RawPair i;let Y:=Sample (tower i).K
  let e:(Fin 4→X)≃(Fin 4→Y):=Equiv.arrowCongr (Equiv.refl _) (sampleEquiv i)
  have miss:{f:Fin 4→X//Miss V x w f}≃{f:Fin 4→Y//fails (S V x w) f}:=Equiv.subtypeEquiv e (fun _=>Iff.rfl)
  have bits:w+1≤width i:=(widths (w+1) (Nat.succ_pos _)).1
  have size_:2*2^w≤Fintype.card (tower i).K:=by rw [cardinal];rw [Nat.mul_comm,←pow_succ];exact Nat.pow_le_pow_right (by decide) bits
  exact (Fintype.card_congr miss ▸ Fintype.card_congr e ▸ four ((support_present V x w).mpr h) size_)
theorem actual_four (V:Verifier):∃q:SampleInput→Input,Computed src q ∧ ∀(x:Input) (w:ℕ), (w+1≤width (trialLevel w) ∧ width (trialLevel w)<2*(w+1)) ∧
    (∀r:RawPair (trialLevel w),GlobalParityWholeRequest.Answers (q (here x w r)) (answer (S V x w) (sampleEquiv _ r)).val) ∧
    ((¬∃u:Fin w→Bool,Accepts V.decider (pair x u))→∀r:RawPair (trialLevel w),answer (S V x w) (sampleEquiv _ r)=0) ∧
    ((∃u:Fin w→Bool,Accepts V.decider (pair x u))→2*Fintype.card {f:Fin 4→RawPair (trialLevel w)//Miss V x w f}<Fintype.card (Fin 4→RawPair (trialLevel w))):=by
  obtain ⟨q,r,h⟩:=queried V;exact ⟨q,r,fun x w=>⟨widths _ (Nat.succ_pos _),fun u=>h (here x w u),all_zero V x w,many V x w⟩⟩
#print axioms actual_four
end Paper7.GlobalParityOrdinary
end
