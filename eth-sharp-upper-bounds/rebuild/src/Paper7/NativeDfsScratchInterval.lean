import Paper7.NativeDfsScratchTrace

/-! Absolute head bounds for a fixed piece of a physical trace, and
their concatenation without charging intervening elapsed time as
space. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
open FiniteControl WordSimulation.MultiTape ReductionLanguages Relativized
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem larger {W Z:ℕ} {h:Fin k→ℤ} (b:Bound h W) (le_:W≤Z):Bound h Z:=by
  intro i;have z:=b i;exact ⟨by omega,by omega⟩

theorem short (M:Machine q k B) (C:Config q k B) (u A W:ℕ) (initial_:Bound C.head A)
    (size:A+u≤W):Contained M C u W:=by
  intro j hj i;have delta:=reach M C j i;have begin_:=initial_ i
  exact ⟨by omega,by omega⟩

theorem pieces (M:Machine q k B) (C S:Config q k B) (t u W:ℕ) (past:run M C t=S)
    (left_:Contained M C t W) (right_:Contained M S u W):Contained M C (t+u) W:=by
  intro j hj i;by_cases left:j≤t
  · exact left_ j left i
  · have eq:j=t+(j-t):=by omega
    rw [eq,Sequential.run_add,past];exact right_ (j-t) (by omega) i

theorem narrow (D:Decider) (x:Word) (t W:ℕ)
    (outer:Contained D.machine (D.initial (Fields.word x)) t W):
    Contained D.machine (D.initial (Fields.word x)) t (min W t):=by
  intro j hj i;have m:=outer j hj i;have h:=reach D.machine (D.initial (Fields.word x)) j i
  change 0-(j:ℤ)≤_ ∧ _≤0+(j:ℤ) at h
  exact ⟨by omega,by omega⟩

theorem zero_slide (C:Config q k 2):slide (fun _=>0) C=C:=by
  apply config_ext
  · rfl
  · funext i;simp [slide]
  · funext i z h;simp [slide]

theorem outside_heads (x y:Word) (i j:ℕ) (W:ℕ) (a:i≤W) (b:j≤W):
    Bound (externalAt x y i j).head W:=by
  intro p;fin_cases p
  · change -(W:ℤ)≤(i:ℤ) ∧ (i:ℤ)≤(W:ℤ);omega
  · change -(W:ℤ)≤(j:ℤ) ∧ (j:ℤ)≤(W:ℤ);omega

theorem fresh_positions (q text:Word) (end_:Fin k→ℤ) (r:Fin d→Bool) (H:ℕ)
    (small:q.length≤H) (b:∀i,0≤end_ i ∧ end_ i≤(H:ℤ)):
    ∀i,let C:=placed (layout k) (framed (externalAt q text q.length 0) (blank end_)
      (fun _ _ _=>false) stop r)
      0≤C.head i ∧ C.head i≤(H:ℤ):=by
  intro i;obtain ⟨i,rfl⟩:=(layout k).surjective i
  change 0≤(joined (externalAt q text q.length 0) (blank end_) (fun _ _ _=>false)).head ((layout k).symm (layout k i)) ∧
    (joined (externalAt q text q.length 0) (blank end_) (fun _ _ _=>false)).head ((layout k).symm (layout k i))≤(H:ℤ)
  rw [Equiv.symm_apply_apply]
  rcases i with i|i
  · fin_cases i
    · change 0≤(q.length:ℤ) ∧ (q.length:ℤ)≤(H:ℤ);omega
    · change 0≤(0:ℤ) ∧ (0:ℤ)≤(H:ℤ);omega
  · rcases i with i|i <;>exact b i

end Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.pieces
