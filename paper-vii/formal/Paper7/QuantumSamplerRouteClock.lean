import Paper7.QuantumSamplerEpochPricing

/-! A completed output bit or one newly consumed fair bit accounts for
each live callback. Only the first callback at a given output position
pays for its original marginal. The same bound applies on every prefix
of the physical run, including an unresolved comparison. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def allowance (n K b h pre off used:ℕ):=(n-pre+(K-off)+1)*b+(n-used)*h
theorem one_fuel (n K b h pre off used price:ℕ) (ok:used+price≤n):
    b+price*h≤allowance n K b h pre off used:=by
  have credit:price≤n-used:=by omega
  have a:b≤(n-pre+(K-off)+1)*b:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  exact Nat.add_le_add a (Nat.mul_le_mul_right h credit)
theorem fuel_next (n K b h pre off used price qpre qoff qused:ℕ)
    (pp:pre≤n) (qq:qpre≤n) (oo:off≤K) (jj:qoff≤K)
    (one:qpre+qoff=pre+off+1) (book:qused=used+price) (ad:qused≤n):
    b+price*h+allowance n K b h qpre qoff qused=allowance n K b h pre off used:=by
  have first:n-pre+(K-off)+1=(n-qpre+(K-qoff)+1)+1:=by omega
  have second:n-used=(n-qused)+price:=by omega
  unfold allowance;rw [first,second];ring
def homeState (D:Decider) (o:Fin D.k) (c:Fin (CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.binary D o).q→Bool)
    (p:Packet) (off:ℕ):=ready D o c false p.body off
def FinishedOrPast (D:Decider) (o:Fin D.k) (K:ℕ) (v:PhysicalState D o):Prop:=
  (∃y j,v=terminal D o y j) ∨ K<v.coinHead
abbrev Arrived (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (K:ℕ) (v:PhysicalState D o) (t S:ℕ):Prop:=
  ∃z,FinishedOrPast D o K z ∧ Sufficient D o w v z t S

theorem advance_clock [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (runs:LocalBudget D o C e)
    (p:Packet) (f:Frame) (K off:ℕ) (short:p.depth≤K) (next:p.out=f.file) (w:ℕ→Bool)
    (c:Fin (CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.binary D o).q→Bool):
    let B:=basic C e (rawSize p.original+K);let H:=core C e p.original
    ∃d,Sufficient D o w (homeState D o c p off) (homeState D o d (.fresh_ f) off) (B+credited p*H) B:=by
  let q:=Packet.fresh_ f
  obtain ⟨t,W,ct,cs,valid⟩:=source_pay D o C e runs p K short false q.body next
  obtain ⟨u,hu,d,inside,at_⟩:=QuantumFairPhysical.callback D o c off w p.body q.body false t W valid
  exact ⟨d,u,(by omega),stays_mono inside ((Nat.le_max_left ..).trans cs),at_⟩

theorem coin_clock [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (runs:LocalBudget D o C e)
    (p:Packet) (z:Live) (K off:ℕ) (short:p.depth≤K) (next:p.out=ask z.file) (w:ℕ→Bool)
    (c:Fin (CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.binary D o).q→Bool):
    let B:=basic C e (rawSize p.original+K);let H:=core C e p.original
    Sufficient D o w (homeState D o c p off) (homeState D o (fun _=>false) (.coin (w off,z)) (off+1)) (B+credited p*H) B:=by
  obtain ⟨t,W,ct,cs,valid⟩:=source_pay D o C e runs p K short true (false::true::z.file) next
  obtain ⟨u,hu,inside,at_⟩:=asking_epoch D o c w p.body (true::z.file) off t W valid
  exact ⟨u,hu.trans ct,stays_mono inside cs,at_⟩

theorem stop_clock [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (runs:LocalBudget D o C e)
    (p:Packet) (y:List Bool) (K off:ℕ) (short:p.depth≤K) (next:p.out=true::true::y) (w:ℕ→Bool)
    (c:Fin (CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.binary D o).q→Bool):
    let B:=basic C e (rawSize p.original+K);let H:=core C e p.original
    Sufficient D o w (homeState D o c p off) (terminal D o y off) (B+credited p*H) B:=by
  obtain ⟨t,W,ct,cs,valid⟩:=source_pay D o C e runs p K short true (true::y) next
  obtain ⟨u,hu,inside,at_,_⟩:=finished_epoch D o c w p.body y off t W valid
  exact ⟨u,hu.trans ct,stays_mono inside cs,at_⟩
#print axioms advance_clock
#print axioms stop_clock
end Paper7.QuantumSamplingBranch
end
