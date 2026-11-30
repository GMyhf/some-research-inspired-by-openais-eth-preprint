import SharpFlowerScanFootprint

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- Same real rank loop with explicit polynomial tariffs: per-rank
time/occupied radius are bounded uniformly and the actual controller
accounts for every rank in x.limit. -/
theorem actual_full_scan_poly (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ K e A a : ℕ, ∀ x : ScanInput k,
      let P := K*(2*x.bound+1)^e
      let Q := 72*(x.bound+1)+28*(A*(8*x.bound)^a)+64
      ∃ t≤P+x.limit*Q, ∃ W≤P+Q,
        FileCall.Returns Z o (Fields.word (x.state 0))
         (Fields.word (x.state x.limit)) t W := by
  classical
  obtain ⟨D,d,A,a,step⟩ := actual_scan_step_poly k
  obtain ⟨Z,o,K,e,run_⟩ := original D d
  refine ⟨Z,o,K,e,A,a,?_⟩
  intro x
  let R:=A*(8*x.bound)^a
  let P:=K*(2*x.bound+1)^e
  let Q:=72*(x.bound+1)+28*R+64
  let flag := fun j=>decide (x.limit≤j)
  have stages (j : ℕ) (hj:j<x.limit) : ∃ t≤R, ∃ W≤R,
      FileCall.Returns D d (Fields.word (false::x.state j))
        (Fields.word (flag (j+1)::x.state (j+1))) t W := by
    obtain ⟨t,ht,W,hw,ret⟩ := step (x.makeStep j hj)
    rw [(x.step_eq j hj).1,(x.step_eq j hj).2] at ret
    have cap := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (x.footprint_bound j hj) a)
    exact ⟨t,ht.trans cap,W,hw.trans cap,ret⟩
  let T j := if h:j<x.limit then (stages j h).choose else 0
  let W j := if h:j<x.limit then (stages j h).choose_spec.2.choose else 0
  have cert : Runs D d x.limit x.state T W flag := by
    refine ⟨by simp [flag,x.limit_pos.ne'],by simp [flag],?_⟩
    intro j hj
    exact ⟨by simp [flag,not_le.mpr hj],
      by simpa only [T,W,dif_pos hj] using (stages j hj).choose_spec.2.choose_spec.2⟩
  have major := controller_tariff x.state T W x.limit x.bound R
    (fun _ hj=>x.state_bound hj)
    (fun j hj=>by simpa only [T,dif_pos hj] using (stages j hj).choose_spec.1)
    (fun j hj=>by simpa only [W,dif_pos hj] using (stages j hj).choose_spec.2.choose_spec.1)
  obtain ⟨t,ht,ret⟩ := run_ x.limit x.state T W flag cert
  let V:=K*((x.state 0).length+(x.state x.limit).length+1)^e
  let W' := max V (spaceAt x.state W x.limit)
  have radius : V≤P := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by
    have a := x.state_bound (Nat.zero_le x.limit)
    have b := x.state_bound (show x.limit≤x.limit from le_rfl)
    omega) e)
  refine ⟨t,?_,W',?_,ret⟩
  · change t≤V+spent x.state T x.limit at ht
    change t≤P+x.limit*Q
    have majorT : spent x.state T x.limit≤x.limit*Q := major.1
    omega
  · change W'≤P+Q
    unfold W'
    exact max_le (by omega) (major.2.trans (Nat.le_add_left _ _))

#print axioms actual_full_scan_poly
end ETHSharpOuter.SparseDfs.Flower

