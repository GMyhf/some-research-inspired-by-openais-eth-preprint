import Paper7.DenseCheckerboardTraffic
import Paper7.DenseCheckerboardSemantics

/-! The original precision guard and the physical batch price are
simultaneous on the source checkerboard parameter sequence. Each
machine is uniform in the raw original table and the requested list. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed.GridInput
open Physical Filter NativeDfsControl NativeDfsControl.Files DenseCreation
open NativeDfsActive.Storage
def guard (w b:ℕ):=max (b*D (gridSide w)+1) (b+4*w+1)
theorem guard_price (b:ℕ):∀ᶠ w:ℕ in atTop,guard w b≤(b+5)*(scale w+1):=by
  filter_upwards [scale_wires] with w h
  have Dpos:1≤D (gridSide w):=by change 0<(gridSide w+1)^2;positivity
  have wcap:w≤scale w:=(Nat.le_mul_of_pos_left _ Dpos).trans (h.1.trans (Nat.le_add_left ..))
  have dcap:D (gridSide w)≤scale w:=Nat.le_add_right ..
  apply max_le
  · nlinarith only [Nat.mul_le_mul_left b dcap,Nat.zero_le (scale w)]
  · nlinarith only [wcap,Nat.zero_le (b*scale w)]
theorem guard_live (w b:ℕ):0<guard w b:=(Nat.succ_pos _).trans_le (Nat.le_max_left ..)
theorem jets {C U:ℕ} (later:limit C U):Computes (file∘Domain.data (C:=C) (U:=U))
    (fun x=>Root.stream Root.jetsAt x.data.root):=by
  apply timed_poly (jet_machine.reindex Domain.data);intro x
  let z:=x.data
  have inc:packetWidth z.w≤packetWidth z.w*((C+92)*((scale z.w).log2+1)):=Nat.le_mul_of_pos_right _ (by positivity)
  exact Nat.add_le_add_right ((Nat.pow_le_pow_right (by decide:0<2) inc).trans ((later _ x.late).trans z.contains)) 1
theorem complete (b:ℕ):∃U, (∀w,U≤w→good w ∧ guard w b≤(b+5)*(scale w+1)) ∧
    Computes (file∘Domain.data (C:=b+5) (U:=U)) (fun x=>Root.stream Root.probesAt x.data.root) ∧
    Computes (file∘Domain.data (C:=b+5) (U:=U)) (fun x=>Root.stream Root.jetsAt x.data.root) ∧
    ∀A e,∃M:ReductionLanguages.Decider,∃o:Fin M.k,∃J h:ℕ,∀x:Batch.bounded (b+5) U A e,
      ∃t≤J*(x.val.base.data.file.length+1)^h,
        NativeDfsControl.FileCall.Returns M o (CircuitLanguages.Fields.word x.val.source)
          (CircuitLanguages.Fields.word x.val.output) t (J*(x.val.base.data.file.length+1)^h):=by
  obtain ⟨u,h⟩:=cutoff (b+5)
  obtain ⟨v,hv⟩:=eventually_atTop.mp (eventually_good.and (guard_price b))
  let U:=max u v
  have later:limit (b+5) U:=fun w large=>h w ((Nat.le_max_left ..).trans large)
  exact ⟨U,fun w large=>hv w ((Nat.le_max_right ..).trans large),raw later,jets later,fun A e=>Batch.all_paid A e later⟩
end Paper7.DenseGridPrice.Indexed.GridInput
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.complete
