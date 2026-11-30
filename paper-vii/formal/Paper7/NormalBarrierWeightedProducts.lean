import Paper7.NormalBarrierWeightedHiding

/-! Complete products and arbitrary finite prefixes of full mode
tuples preserve exactly the printed M/16 divisor. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedLocals
open NativeNetwork NativePackets SourceHost SourceSeats SourceFilling
open scoped BigOperators Classical
set_option maxHeartbeats 1300000
variable {E S R : Type} [Fintype E] [Fintype S] [DecidableEq S] [CommRing R] {w a h : ℕ}
  (H : Model E S w) (l : S→Word a 64) (c : E→Word a 64) (ha : 0<a)
  (fit : ∀u v,adjust (oldLoad H.incidence l c u v)≤height a (OrdinaryMenu.baselineQuarter a h))

theorem whole_groups (z : Fin w→R) (i : Fin a) :
    64*(wires (layout H l c ha fit z).P/(16*64))=wires (layout H l c ha fit z).P/16 :=
  MarkedSeats.whole_exponent (OrdinaryMenu.splitCopies a h ha) i (by decide) rfl
    (OrdinaryMenu.marker_balance a h ha)

theorem mode_sums {n : ℕ} (z : Fin w→R) (i : Fin a)
    (t : FinitePrecision.Word (a+1)) (ζ : R) (base : TruncatedProbeMenu.Base→+*R)
    (active : ModeLabels.Active i.val t)
    {I : Type} (selected : Finset I)
    (β : I→SelectedRows.Address (SourceSeats.symbols (r:=64) (b:=2*OrdinaryMenu.baselineQuarter a h) i) i.val n) :
    (2:R)^(wires (layout H l c ha fit z).P/16)∣
      ∑u∈selected,∏g : Fin 64,contraction
        (SelectedRecurrence.childNet (SourceSeats.symbols i) i.isLt t ζ
          (layout H l c ha fit z) (OrdinaryMenu.owners H.incidence l c (H.tensor z) ha fit i) (β u) g) := by
  rw [←whole_groups H l c ha fit z i]
  apply Finset.dvd_sum;intro u _
  rw [show 64*(wires (layout H l c ha fit z).P/(16*64))=
      ∑_g : Fin 64,wires (layout H l c ha fit z).P/(16*64) by simp]
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun g _=>all_children H l c ha fit z i t ζ base active (β u) g)

end Paper7.NormalBarrier.OwnedLocals
#print axioms Paper7.NormalBarrier.OwnedLocals.mode_sums
