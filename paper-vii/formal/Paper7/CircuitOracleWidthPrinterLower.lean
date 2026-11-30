import Paper7.CircuitOracleWidthPrinterPhysical

/-! A single completion for each admissible, genuinely computable
thin width defeats every fixed same-oracle solver, even on the
explicit, zero-or-one solution files of near-linear description size. -/
namespace Paper7.CircuitLanguages.Relativized.Gates.Lower
open Counter ReductionLanguages Filter Asymptotics

theorem thin_regime {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) :
    ∃R : Stage.Regime (Payload.scheme (Stage.Thin.growth w)),R.w=w ∧ ∀n,R.T n=2^(w n/4) := by
  let g:=Stage.Thin.growth w
  let P:=Payload.scheme g
  have pad : ∀z,g z.length≤P.pad z := fun z=>by change g z.length≤Payload.pad g z;unfold Payload.pad;omega
  obtain ⟨K,good⟩:=eventually_atTop.1 (Stage.Thin.bounds P h pad)
  let R : Stage.Regime P:=⟨w,Stage.Thin.descriptions,Stage.Thin.time w,K,good⟩
  exact ⟨R,rfl,fun _=>rfl⟩

theorem thin_files {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (computed : WidthMachine.Computes w) :
    ∃R : Stage.Regime (Payload.scheme (Stage.Thin.growth w)),R.w=w ∧ (∀n,R.T n=2^(w n/4)) ∧
      let A:=(Payload.scheme (Stage.Thin.growth w)).oracle R.full
      ∀(q k : ℕ) (M : Relativized.Machine q k) (a c : ℕ) (r : ℕ→ℝ),r =o[atTop] (fun j : ℕ=>(j:ℝ)) →
        ¬∀ᶠn in atTop,∀x : Fin n→Bool,(GatePrinter.output w ⟨n,x⟩).1≤16*(n+2)*(1+(n+3).log2) →
          (∀y z,(one (List.ofFn x) (w n)).value A y=true → (one (List.ofFn x) (w n)).value A z=true → y=z) →
          proposed M A w a c r ⟨n,x⟩ := by
  obtain ⟨R,width,clock⟩:=thin_regime h
  refine ⟨R,width,clock,?_⟩
  dsimp only
  intro q k M a c r slow
  have W:=GatePrinter.thin_polynomial h
  have large:=tendsto_atTop.2 (Stage.Thin.diverges h)
  have reject:=excluded R (WidthMachine.printer computed) (WidthMachine.portFile computed) (WidthMachine.total computed) M
    (by rw [width];exact WidthMachine.physical computed) (WidthMachine.polynomial computed W) (by rw [width];exact W)
    (by rw [width];exact thin_log h) (by rw [width];exact large) (by simpa only [width] using clock) a c r slow
  rw [width] at reject
  intro all
  apply reject
  filter_upwards [all,Stage.Thin.width_le h] with n solver fits
  intro x
  apply solver x
  · simpa only [Counter.sourceWord,List.length_ofFn] using
      File.linear_log (List.ofFn x) (w n) (by simpa only [List.length_ofFn] using fits)
  · exact fun y z=>File.promised R ⟨n,x⟩ y z

end Paper7.CircuitLanguages.Relativized.Gates.Lower
#print axioms Paper7.CircuitLanguages.Relativized.Gates.Lower.thin_files
