import Paper7.CircuitRaceFirstProgram
import Paper7.CircuitLanguageScratchClose

namespace Paper7.CircuitRace.FirstRecord
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open FiniteControl Scratch
open Scratch.Map (externalAt files ex_move)
open Relativized.Counter

theorem homed (q text:Word) (i:ℤ):
    travel (state q text i ((text.length:ℤ)-1) back) (state q text i 0 stop) (text.length+1):=by
  have walk (t:ℕ) (lim:t≤text.length):
      travel (state q text i ((text.length:ℤ)-1) back)
        (state q text i ((text.length:ℤ)-1-t) back) t:=by
    induction t with
    | zero=>simp only [Nat.cast_zero,sub_zero];rfl
    | succ t ih=>
      let j:ℤ:=text.length-1-t
      let ex:=externalAt q text i j
      have index:0≤j ∧ j<text.length:=by dsimp [j];omega
      have hit:scanned ex 1 1=true:=by
        change outTape text.reverse j 1=true
        rw [output_cells]
        obtain ⟨n,eq⟩:=Int.eq_ofNat_of_zero_le index.1
        rw [eq]
        exact (at_cell (Fields.word text) n (by change n<text.length;omega)).2
      have op:command back Fin.elim0 (scanned ex)=some (emit back (scanned ex) (Scratch.Map.external 1 0)):=by
        change (if scanned ex 1 1 then _ else _)=_;rw [hit];rfl
      have step:=moved back back ex _ op
      rw [show change ex (Scratch.Map.external 1 0)=externalAt q text i (j-1) by
        dsimp only [ex];rw [ex_move];simp [displacement,sub_eq_add_neg]] at step
      have joined:=join (ih (by omega)) step
      simpa only [state,j,Nat.cast_succ,sub_sub] using joined
  have all:=walk text.length le_rfl
  rw [show (text.length:ℤ)-1-text.length= -1 by omega] at all
  let ex:=externalAt q text i (-1)
  have miss:scanned ex 1 1=false:=left_blank text.reverse (-1) (by decide) 1
  have op:command back Fin.elim0 (scanned ex)=some (emit stop (scanned ex) (Scratch.Map.external 1 2)):=by
    change (if scanned ex 1 1 then _ else _)=_;rw [miss];rfl
  have last:=moved back stop ex _ op
  rw [show change ex (Scratch.Map.external 1 2)=externalAt q text i 0 by
    dsimp only [ex];rw [ex_move];simp [displacement]] at last
  exact join all last

theorem original (q:Word):device.initial (Fields.word q)=placed (.refl _) (state q [] 0 0 skip):=by
  apply config_ext
  · rfl
  · funext i;fin_cases i <;>rfl
  · funext i z b
    rw [ordinary_initial_tape]
    change (if i.val=0 then Relativized.RawWriter.sourceCell (Fields.word q) z b else false)=
      (externalAt q [] 0 0).tape i z b
    fin_cases i
    · rfl
    · change false=outTape [].reverse z b
      rw [output_cells]
      simp [Relativized.RawWriter.sourceCell,Fields.word]

theorem halted (q text:Word) (i:ℤ):device.stopped (placed (.refl _) (state q text i 0 stop)):=
  (FiniteControl.stopped (Equiv.refl (Fin 2)) command _).mpr rfl

theorem final_cells (q text:Word) (i:ℤ):
    (placed (.refl _) (state q text i 0 stop)).head output=0 ∧
      ∀z b,(placed (.refl _) (state q text i 0 stop)).tape output z b=
        Relativized.RawWriter.sourceCell (Fields.word text) z b:=by
  refine ⟨rfl,?_⟩;intro z b
  exact output_cells text z b

end Paper7.CircuitRace.FirstRecord
#print axioms Paper7.CircuitRace.FirstRecord.homed
#print axioms Paper7.CircuitRace.FirstRecord.original
