import Paper7.QuantumSamplerClockFailure

/-! Truncated running time and peak space are actual observables of
the finite local machine. Fair completions agreeing on the first N
bits have identical configurations throughout the first N ticks. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
def HaltsAt (D:Decider) (o:Fin D.k) (x:PhysicalState D o):Prop:=∃y j,x=terminal D o y j
def spentTime (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (z:CircuitInput) (N:ℕ):ℕ:=
  if h:∃t,t≤N ∧ HaltsAt D o (trace (fair D o) w (originalState D o z) t) then Nat.find h else N
def spentSpace (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (z:CircuitInput) (N:ℕ):ℕ:=
  Finset.univ.sup (fun t:Fin (N+1)=>Finset.univ.sup (fun i=>(trace (fair D o) w (originalState D o z) t.val).head i |>.natAbs))
theorem reads_at_most (M:Machine Q k B) (w:ℕ→Bool) (s:State Q k B) (j:ℕ):
    (trace M w s j).coinHead≤s.coinHead+j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    let c:=trace M w s j
    have h:(tick M w c).coinHead≤c.coinHead+1:=by
      unfold tick;cases M.transition c.control c.observe with
      | stop=>exact Nat.le_succ _
      | deterministic a=>exact Nat.le_succ _
      | request l r=>rfl
    change (tick M w c).coinHead≤_;change c.coinHead≤s.coinHead+j at ih;omega
theorem same_trace (M:Machine Q k B) (w v:ℕ→Bool) (s:State Q k B) (n:ℕ)
    (same:∀j<s.coinHead+n,w j=v j):trace M w s n=trace M v s n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have prior:=ih (fun j hj=>same j (by omega))
    let c:=trace M w s n
    change tick M w c=tick M v (trace M v s n);rw [←prior]
    have eq:w c.coinHead=v c.coinHead:=same _ (by have q:=reads_at_most M w s n;change c.coinHead≤_ at q;omega)
    change tick M w c=tick M v c
    unfold tick;cases M.transition c.control c.observe <;>simp only [eq]
theorem spent_bounded (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (z:CircuitInput) (N:ℕ):
    spentTime D o w z N≤N ∧ spentSpace D o w z N≤N:=by
  constructor
  · unfold spentTime;split
    next h=>exact (Nat.find_spec h).1
    next=>rfl
  · apply Finset.sup_le;intro t _;apply Finset.sup_le;intro i _
    have ⟨l,r⟩:=zero_stays (fair D o) w (originalState D o z) N (fun _=>rfl) t.val (by omega) i
    generalize (trace _ _ _ _).head i=a at *
    cases a with
    | ofNat u=>simp_all
    | negSucc u=>simp_all;omega
theorem observed (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (z:CircuitInput) (T S N:ℕ)
    (finished:InBudget D o w z T S):spentTime D o w z N≤T ∧ spentSpace D o w z N≤S:=by
  obtain ⟨y,j,u,hu,within,end_⟩:=finished
  constructor
  · by_cases small:u≤N
    · have h:∃t,t≤N ∧ HaltsAt D o (trace (fair D o) w (originalState D o z) t):=⟨u,small,y,j,end_⟩
      unfold spentTime;rw [dif_pos h];exact (Nat.find_min' h ⟨small,y,j,end_⟩).trans hu
    · exact (spent_bounded D o w z N).1.trans (by omega)
  · apply Finset.sup_le;intro t _;apply Finset.sup_le;intro i _
    have heads:-(S:ℤ)≤(trace (fair D o) w (originalState D o z) t.val).head i ∧
        (trace (fair D o) w (originalState D o z) t.val).head i≤(S:ℤ):=by
      by_cases earlier:t.val≤u
      · exact within _ earlier i
      · have span:t.val=u+(t.val-u):=by omega
        rw [span,split,end_,frozen _ _ _ rfl];change -(S:ℤ)≤(if i=_ then (0:ℤ) else 0) ∧ (if i=_ then (0:ℤ) else 0)≤S;simp
    generalize (trace _ _ _ _).head i=a at *
    cases a with
    | ofNat u=>simp_all
    | negSucc u=>simp_all;omega
#print axioms same_trace
#print axioms observed
end Paper7.QuantumSamplingBranch
end
