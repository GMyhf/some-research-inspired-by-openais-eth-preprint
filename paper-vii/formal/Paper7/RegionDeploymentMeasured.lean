import Paper7.NativeDfsMeasuredIteration
/-! Charge the actual iteration controller separately for each row's regional
runtime. This preserves sums of dissimilar regional exponential rates. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem iteration_cost (xs:ℕ→Word) (ts:ℕ→ℕ) (price:ℕ→ℝ) (L n:ℕ)
    (sizes:∀j≤n,(xs j).length≤L) (bills:∀j<n,(ts j:ℝ)≤price j):
    (spent xs ts n:ℝ)≤∑j∈Finset.range n,(((116*(L+1):ℕ):ℝ)+28*price j):=by
  induction n with
  | zero=>simp [spent]
  | succ n ih=>
    have prev:=ih (fun j hj=>sizes j (by omega)) (fun j hj=>bills j (by omega))
    have bound:=charge (xs n) (xs (n+1)) (ts n) L (sizes n (by omega)) (sizes _ le_rfl)
    have step:((fee (xs n) (xs (n+1)) (ts n):ℕ):ℝ)≤((116*(L+1):ℕ):ℝ)+28*price n:=by
      have h:((fee (xs n) (xs (n+1)) (ts n):ℕ):ℝ)≤((116*(L+1):ℕ):ℝ)+28*(ts n:ℝ):=by exact_mod_cast bound
      exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (bills n (by omega)) (by norm_num)) _)
    have next:spent xs ts (n+1)=spent xs ts n+fee (xs n) (xs (n+1)) (ts n):=by simp [spent,List.range_succ]
    rw [next,Nat.cast_add,Finset.sum_range_succ];exact add_le_add prev step

theorem measured_iteration (D:Decider) (o:Fin D.k):∃Z:Decider,∃a:Fin Z.k,∃A e:ℕ,
    ∀(n:ℕ) (xs:ℕ→Word) (L W:ℕ) (price:ℕ→ℝ),0<n→(∀j≤n,(xs j).length≤L)→
    (∀j<n,∃u:ℕ,(u:ℝ)≤price j ∧ FileCall.Returns D o (Fields.word (false::xs j))
      (Fields.word (decide (j+1=n)::xs (j+1))) u W)→
    let F:=A*(L+1)^e
    ∃t:ℕ,(t:ℝ)≤(F:ℝ)+∑j∈Finset.range n,(((116*(L+1):ℕ):ℝ)+28*price j) ∧
      FileCall.Returns Z a (Fields.word (xs 0)) (Fields.word (xs n)) t (F+16*W):=by
  obtain ⟨Z,a,B,b,run_⟩:=original D o
  have poly:PolyBound (fun L=>B*(2*L+1)^b+116*(L+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,a,A,e,?_⟩;intro n xs L W price nonempty sizes steps
  let ts:ℕ→ℕ:=fun j=>if hj:j<n then (steps j hj).choose else 0
  let flag:ℕ→Bool:=fun j=>decide (j=n)
  have entry (j:ℕ) (live:j<n):(ts j:ℝ)≤price j ∧ FileCall.Returns D o (Fields.word (false::xs j))
      (Fields.word (flag (j+1)::xs (j+1))) (ts j) W:=by dsimp only [ts];rw [dif_pos live];exact (steps j live).choose_spec
  have route:Runs D o n xs ts (fun _=>W) flag:=by
    refine ⟨decide_eq_false (Nat.ne_of_lt nonempty),decide_eq_true rfl,?_⟩
    intro j hj;exact ⟨decide_eq_false (Nat.ne_of_lt hj),(entry j hj).2⟩
  obtain ⟨t,ht,ret⟩:=run_ n xs ts (fun _=>W) flag route
  have old:B*((xs 0).length+(xs n).length+1)^b≤B*(2*L+1)^b:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;have:=sizes 0 (by omega);have:=sizes n le_rfl;omega
  let F:=A*(L+1)^e;have cap:B*(2*L+1)^b+116*(L+1)≤F:=pay L
  have front:B*((xs 0).length+(xs n).length+1)^b≤F:=old.trans (by omega)
  have time_:=iteration_cost xs ts price L n sizes (fun j hj=>(entry j hj).1)
  have t0:(t:ℝ)≤((B*((xs 0).length+(xs n).length+1)^b:ℕ):ℝ)+(spent xs ts n:ℝ):=by exact_mod_cast ht
  have sp:=space_le xs (fun _=>W) n L W sizes (fun _ _=>le_rfl)
  exact ⟨t,t0.trans (add_le_add (Nat.cast_le.mpr front) time_),space_mono ret (by change max _ _≤F+16*W;omega)⟩

end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.measured_iteration
