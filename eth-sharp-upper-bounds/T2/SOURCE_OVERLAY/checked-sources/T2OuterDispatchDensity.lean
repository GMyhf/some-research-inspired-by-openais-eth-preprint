import T2OuterDispatchMeasured

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse CanonicalStreamExact CanonicalSource
open SharpETH.GeneralSender.ClauseBank
open scoped BigOperators

private def occurs {n : Nat} (rows : List (List Nat)) (v : Fin n) (b : Bool) : Nat :=
  (rows.filter (fun r=>decide ((Polarity.sourceName n (v,b)).val ∈ r))).length

private theorem clause_charge {n : Nat} (rows : List (List Nat))
    (a : ∀ r∈rows, ∃ v : Fin n, ∃ b : Bool, (Polarity.sourceName n (v,b)).val ∈ r) :
    rows.length ≤ ∑ v : Fin n, (occurs rows v false + occurs rows v true) := by
  classical
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have tail := ih (fun q h=>a q (List.mem_cons_of_mem _ h))
    obtain ⟨v,b,hit⟩ := a r (List.mem_cons_self ..)
    let tick (w : Fin n) (c : Bool) :=
      if (Polarity.sourceName n (w,c)).val ∈ r then 1 else 0
    have cons (w : Fin n) (c : Bool) :
        occurs (r::rs) w c = tick w c + occurs rs w c := by
      by_cases s : (Polarity.sourceName n (w,c)).val ∈ r
      · simp [occurs,tick,s,Nat.add_comm]
      · simp [occurs,tick,s]
    have one : 1 ≤ tick v false + tick v true := by
      cases b
      · have e : tick v false=1 := if_pos hit
        rw [e]
        exact Nat.le_add_right _ _
      · have e : tick v true=1 := if_pos hit
        rw [e]
        exact Nat.le_add_left _ _
    have tally : 1 ≤ ∑ w : Fin n, (tick w false + tick w true) :=
      one.trans (Finset.single_le_sum (fun i _=>Nat.zero_le (tick i false+tick i true))
        (Finset.mem_univ v))
    have separate : (∑ w : Fin n, (occurs (r::rs) w false + occurs (r::rs) w true)) =
        (∑ w : Fin n, (tick w false + tick w true)) +
        (∑ w : Fin n, (occurs rs w false + occurs rs w true)) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [cons,cons]
      omega
    rw [separate]
    simp only [List.length_cons]
    omega

/-- A nontrivial actual terminal source contains at most n B clauses, where
B is the very occurrence bound physically recomputed by Tanner. -/
theorem actual_terminal_measured_density {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode))
    (m : x.M = ETHSharpOuter.sourceParameter k x.vars)
    (m2 : 2 ≤ x.M) (hk : 0 < k)
    (stop : ∀ c H, ¬ violation x.form x.M c H) :
    (actualTannerLeaf x h).m ≤ x.vars * (actualTannerLeaf x h).B k := by
  let s := actualTannerLeaf x h
  let rows := codesRows (normalized x.leafDecode)
  have hit (r : List Nat) (hr : r∈rows) :
      ∃ v : Fin x.vars, ∃ b : Bool, (Polarity.sourceName x.vars (v,b)).val ∈ r := by
    obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hr
    have pos : 0<C.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (fun e=>live_no_empty x.leafDecode h (e ▸ hc)))
    have len : 0<(codes ⟨x.vars,C⟩).length := by
      rw [codes_width]
      exact pos
    cases e : codes ⟨x.vars,C⟩ with
    | nil => simp [e] at len
    | cons c tl =>
      have hm : c∈codes ⟨x.vars,C⟩ := by simp [e]
      let p := (Polarity.sourceName x.vars).symm
        (⟨c,codes_fit ⟨x.vars,C⟩ c hm⟩ : Fin (2*x.vars))
      refine ⟨p.1,p.2,?_⟩
      change (Polarity.sourceName x.vars (p.1,p.2)).val ∈ codes ⟨x.vars,C⟩
      rw [show (p.1,p.2)=p from Prod.eta _]
      simpa only [p,Equiv.apply_symm_apply] using hm
  change rows.length ≤ x.vars*s.B k
  calc
    _ ≤ ∑ v : Fin x.vars, (occurs rows v false + occurs rows v true) :=
      clause_charge rows hit
    _ ≤ ∑ _v : Fin x.vars, s.B k := Finset.sum_le_sum fun i _=>
      actual_tanner_leaf_cap x h m m2 hk stop i
    _ = _ := by simp

#print axioms actual_terminal_measured_density
/-- The genuinely launched Tanner basis consumes at most 3n homogeneous
rows on every nontrivial terminal leaf. Together with the 3n-rank greedy
schedule this gives at most 6n parity rows for every score and final call. -/
theorem actual_terminal_tanner_rows_le {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode))
    (m : x.M = ETHSharpOuter.sourceParameter k x.vars)
    (m2 : 2 ≤ x.M) (hk : 0 < k)
    (stop : ∀ c H, ¬ violation x.form x.M c H) :
    let s := actualTannerLeaf x h
    ETHSharpOuter.BinaryCodeParams.totalRows s.m (s.B k) ≤ 3*x.vars := by
  let s := actualTannerLeaf x h
  have npos : 0 < x.vars := s.property.1
  have mpos : 0 < s.m := s.property.2
  have bpos : 0 < s.B k := by
    change 0 < 4*(2^(ETHSharpOuter.ThinSparse.safetyExponent k+2)*
      (Nat.clog 2 x.vars+1)^2)^(k-1)
    exact Nat.mul_pos (by decide)
      (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _))))
  exact ETHSharpOuter.BinaryCodeParams.totalRows_le npos mpos bpos
    (actual_terminal_measured_density x h m m2 hk stop)

#print axioms actual_terminal_tanner_rows_le

end ETHSharpOuter.SparseDfs.Flower.LeafRenderer
