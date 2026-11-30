import Paper7.QuantumSamplerInitialCharge

/-! A genuine arrival beyond the analysis cursor cannot precede any
certified smaller final cursor. This converts a successful fair prefix
into a real clock and an all-configuration head-space bound. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem tick_cursor (M:Machine Q k B) (w:ℕ→Bool) (s:State Q k B):s.coinHead≤(tick M w s).coinHead:=by
  unfold tick
  cases M.transition s.control s.observe with
  | stop=>rfl
  | deterministic op=>rfl
  | request l r=>exact Nat.le_succ _
theorem trace_cursor (M:Machine Q k B) (w:ℕ→Bool) (s:State Q k B) (t:ℕ):s.coinHead≤(trace M w s t).coinHead:=by
  induction t with
  | zero=>rfl
  | succ t ih=>exact ih.trans (tick_cursor M w _)
theorem certified {D:Decider} {o:Fin D.k} {w:ℕ→Bool} {K t S:ℕ} {x:PhysicalState D o} {y:List Bool} {off:ℕ}
    (now:Arrived D o w K x t S) (fin:Emitted D o w x y off) (small:off≤K):
    Sufficient D o w x (terminal D o y off) t S:=by
  obtain ⟨z,h,u,hu,inside,arrive⟩:=now
  rcases h with ⟨y',j,rfl⟩|past
  · have old:Emitted D o w x y' j:=by
      refine ⟨u,fun v=>?_⟩;rw [split,arrive];exact frozen _ _ _ rfl _
    obtain ⟨rfl,rfl⟩:=emitted_unique D o w x y' y j off old fin
    exact ⟨u,hu,inside,arrive⟩
  · obtain ⟨v,st⟩:=fin
    have monotone:=trace_cursor (fair D o) w z v
    have again:trace (fair D o) w z v=terminal D o y off:=by rw [←arrive,←split,Nat.add_comm];exact st u
    rw [again] at monotone;change z.coinHead≤off at monotone;omega
def instant [GateTariff] (C e:ℕ) (z:CircuitInput) (K:ℕ):=let L:=rawSize z.original
  openFee C e z.file.length+(z.n+K+1)*basic C e (L+K)+z.n*core C e z.original
def peak (C e:ℕ) (z:CircuitInput) (K:ℕ):=max (openFee C e z.file.length) (basic C e (rawSize z.original+K))
theorem begins [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (boot_:BootBudget D o C e)
    (w:ℕ→Bool) (z:CircuitInput) (K:ℕ):
    Arrived D o w K (originalState D o z) (instant C e z K) (peak C e z K):=by
  obtain ⟨c,first⟩:=opened D o C e boot_ w z
  let root:=Packet.fresh_ (initFrame z)
  obtain ⟨v,done_,arr⟩:=budgeted D o C e run_ w z.original K (z.n+K) root 0 c rfl (Nat.zero_le _) (by rfl) (by change 0+0+(z.n+K)=z.n+K;omega)
  obtain ⟨u,hu,ss,h⟩:=first;obtain ⟨t,ht,tt,hit⟩:=arr
  refine ⟨v,done_,u+t,?_,joined _ _ _ _ _ _ _ _ h ss tt,?_⟩
  · change t≤(z.n-0+(K-0)+1)*basic C e (rawSize z.original+K)+(z.n-0)*core C e z.original at ht
    simp only [Nat.sub_zero] at ht;simp only [instant];omega
  · rw [split,h];exact hit
#print axioms begins
#print axioms certified
end Paper7.QuantumSamplingBranch
end
