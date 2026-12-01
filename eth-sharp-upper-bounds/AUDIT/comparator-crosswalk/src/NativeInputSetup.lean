import InputSetup
import FileCallMiddle

namespace SharpETH.Crosswalk.Setup
open OAI.Algorithms.SubexponentialSAT Computation SqrtLogSpace
open Turing
open Paper7.ReductionLanguages Paper7.WordSimulation Paper7.CircuitLanguages.Relativized
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Routines
open SharpETH.Crosswalk.Native
set_option linter.unusedSimpArgs false
noncomputable section

/-- Literal read on a physical input at every signed offset. -/
theorem nth_word (w : List Bool) (z : ℤ) :
    (Tape.mk₁ (w.map some)).nth z = if z < 0 then none else w[z.toNat]? := by
  cases z with
  | ofNat n =>
    change (Tape.mk₁ (w.map some)).nth (n:ℤ) = _
    rw [Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,ListBlank.nth_mk]
    have nn : ¬(n:ℤ)<0 := by omega
    by_cases h : n < w.length
    · have hl : n<(w.map some).length := by simpa using h
      simp [List.getI_eq_getElem _ hl, h, nn]
    · have hl : (w.map some).length≤n := by simpa using Nat.le_of_not_gt h
      simp [List.getI_eq_default _ hl,h,Nat.le_of_not_gt h,nn]; rfl
  | negSucc n =>
    rw [if_pos (by omega)]
    change (ListBlank.mk ([] : List (Option Bool))).nth n = none
    rw [ListBlank.nth_mk,List.getI_eq_default _ (by simp)]; rfl

theorem nth_value (w : List Bool) (z : ℤ) :
    ((Tape.mk₁ (w.map some)).nth z).getD false=RawWriter.sourceCell (Paper7.CircuitLanguages.Fields.word w) z 0 := by
  rw [nth_word]
  by_cases hz:z<0
  · simp [RawWriter.sourceCell,hz]
  · by_cases hw:z.toNat<w.length
    · simp [RawWriter.sourceCell,Paper7.CircuitLanguages.Fields.word,hz,hw,List.get_eq_getElem]
    · simp [RawWriter.sourceCell,Paper7.CircuitLanguages.Fields.word,hz,hw,Nat.le_of_not_gt hw]

theorem nth_presence (w : List Bool) (z : ℤ) :
    ((Tape.mk₁ ((ones w).map some)).nth z).getD false=RawWriter.sourceCell (Paper7.CircuitLanguages.Fields.word w) z 1 := by
  rw [nth_word]
  by_cases hz:z<0
  · simp [RawWriter.sourceCell,hz]
  · by_cases hw:z.toNat<w.length
    · simp [RawWriter.sourceCell,Paper7.CircuitLanguages.Fields.word,hz,hw,ones]
    · simp [RawWriter.sourceCell,Paper7.CircuitLanguages.Fields.word,hz,hw,ones,Nat.le_of_not_gt hw]

theorem nth_blank (z : ℤ) : (blank.nth z).getD false = false := by
  have h:=nth_word [] z
  change blank.nth z = _ at h
  rw [h]; simp

def presenceIndex (R : Routine) : Fin (hardware R).tapeCount := finProdFinEquiv (inputSeed R,(1:Fin 2))

theorem presence_ne (R : Routine) : presenceIndex R≠(hardware R).inputTape := by
  change finProdFinEquiv (inputSeed R,(1:Fin 2)) ≠ finProdFinEquiv (inputSeed R,(0:Fin 2))
  simp

theorem initial_cells (R : Routine) (x : Input) (j : Fin R.device.k) (z : ℤ) (b : Fin 2) :
    (R.device.initial x).tape j z b = if j=inputSeed R then RawWriter.sourceCell x z b else false := by
  have eq : (j=inputSeed R) ↔ j.val=0 := by change (j=⟨0,_⟩)↔_; exact Fin.ext_iff
  simp only [eq,Decider.initial,MultiTape.initial,MultiTape.initialCell,Decider.inputStart,
    MultiTape.seedValue,RawWriter.sourceCell]
  split_ifs <;> simp_all

theorem ready_rep (R : Routine) (w : List Bool) :
    Rep (R.device.initial (Paper7.CircuitLanguages.Fields.word w))
      (banks (hardware R) (presenceIndex R) (Tape.mk₁ (w.map some)) (Tape.mk₁ ((ones w).map some)) blank) := by
  intro j z
  let D:= (hardware R)
  have ev : D.inputTape=finProdFinEquiv (inputSeed R,(0:Fin 2)) := rfl
  have ep : presenceIndex R=finProdFinEquiv (inputSeed R,(1:Fin 2)) := rfl
  obtain ⟨⟨i,b⟩,rfl⟩:=finProdFinEquiv.surjective j
  change _=(R.device.initial _).tape (lane (finProdFinEquiv (i,b))).1 (0+z) (lane (finProdFinEquiv (i,b))).2
  simp only [lane,Equiv.symm_apply_apply,zero_add,initial_cells]
  change ((banks D (presenceIndex R) (Tape.mk₁ (w.map some)) (Tape.mk₁ ((ones w).map some)) blank (finProdFinEquiv (i,b))).nth z).getD false = _
  have eq (c : Fin 2) : (finProdFinEquiv (i,b) = finProdFinEquiv (inputSeed R,c)) ↔ i=inputSeed R ∧ b=c :=
    ⟨fun h => Prod.mk.inj (finProdFinEquiv.injective h),by rintro ⟨rfl,rfl⟩; rfl⟩
  simp only [banks,ev,ep,eq]
  by_cases hi:i=inputSeed R
  · subst i
    fin_cases b
    · simpa using nth_value w z
    · simpa using nth_presence w z
  · simp [hi,nth_blank]

/-- A host with additional tapes can project any matching configuration to the
serial machine; no particular visited-interval ledger or layout of other host tapes
is needed for this start-state fact. -/
theorem initial_of_banks (R : Routine) (w : List Bool) (c : LocatedCfg (hardware R))
    (state : c.config.state = .inr (hardware R).start)
    (tapes : c.config.tapes = banks (hardware R) (presenceIndex R)
        (Tape.mk₁ (w.map some)) (Tape.mk₁ ((ones w).map some)) blank)
    (heads : c.position = fun _ => 0) :
    initial R (Paper7.CircuitLanguages.Fields.word w) c :=
  ⟨_,ready_rep R w,state,tapes,heads⟩

/-- Native registered start is *proved*, not required from the caller. l and u
are arbitrary only because the serial simulator reads neither historical meter. -/
theorem installed_initial (R : Routine) (w : List Bool) (l u : Fin (hardware R).tapeCount → ℤ) :
    initial R (Paper7.CircuitLanguages.Fields.word w) (ready (hardware R) (presenceIndex R) w l u) :=
  ⟨_,ready_rep R w,rfl,rfl,rfl⟩

end
end SharpETH.Crosswalk.Setup
#print axioms SharpETH.Crosswalk.Setup.installed_initial
