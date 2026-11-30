import Paper7.CircuitRaceSelection
import Paper7.CircuitRaceStorage

/-! A uniform round on a run-time list of complete machine snapshots:
inspect real halting flags, take the first complete output if present,
otherwise execute one transition of every listed candidate. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Scratch.Map (media)

def advance (D:Decider) (ss:List (Configuration D.q D.k)):=ss.map (Configuration.next D)
def round (D:Decider) (o:Fin D.k) (ss:List (Configuration D.q D.k)):Word:=
  if (chosen D o ss).isSome then chosenWord D o ss else false::media Configuration.file (advance D ss)

theorem advance_computed (D:Decider):
    Computes (media Configuration.file) (fun ss=>media Configuration.file (advance D ss)):=by
  have h:=MapFiles.computes_map Configuration.file (fun s:Configuration D.q D.k=>(s.next D).file)
    (Configuration.next_file D).computes
  apply h.congr;intro ss;simp only [advance,media,List.map_map];rfl

theorem round_computed (D:Decider) (o:Fin D.k):
    Computes (fun ss=>false::media Configuration.file ss) (round D o):=by
  let packet:=fun ss:List (Configuration D.q D.k)=>pair (chosenWord D o ss) (media Configuration.file (advance D ss))
  have gathered:Computes (media Configuration.file) packet:=(selected D o).both (advance_computed D)
  have flag:Prints packet (fun ss=>[(chosen D o ss).isSome]):=
    (copy packet).first.then_ (takeBit _ _)
  have select:Prints packet (round D o):=choose flag (copy packet).first ((copy packet).second.tag false)
  have ready:Computes (fun ss:List (Configuration D.q D.k)=>false::media Configuration.file ss)
      (media Configuration.file):=(dropOne (fun _=>false) (media Configuration.file)).computes
  exact (ready.then_ gathered).then_ select.computes

theorem round_continue (D:Decider) (o:Fin D.k) (ss:List (Configuration D.q D.k))
    (none:chosen D o ss=none):round D o ss=false::media Configuration.file (advance D ss):=by
  simp only [round,none,Option.isSome_none,Bool.false_eq_true,if_false]

theorem round_finish (D:Decider) (o:Fin D.k) (ss:List (Configuration D.q D.k)) (y:Word)
    (some:chosen D o ss=some y):round D o ss=true::y:=by
  simp only [round,chosenWord,some,Option.isSome_some,if_true,Option.getD_some]

def originals (D:Decider) (xs:List Word):=xs.map (Configuration.initial D)

theorem originals_computed (D:Decider):
    Computes (media (id:Word→Word)) (fun xs=>media Configuration.file (originals D xs)):=by
  have h:=MapFiles.computes_map (id:Word→Word) (fun x=>(Configuration.initial D x).file)
    (Configuration.initial_printed D).computes
  apply h.congr;intro xs;simp only [originals,media,List.map_map];rfl

def snapshots (D:Decider) (xs:List Word) (t:ℕ):=xs.map (fun x=>Configuration.run D x t)

theorem snapshots_zero (D:Decider) (xs:List Word):snapshots D xs 0=originals D xs:=rfl
theorem snapshots_next (D:Decider) (xs:List Word) (t:ℕ):
    snapshots D xs (t+1)=advance D (snapshots D xs t):=by
  simp only [snapshots,advance,List.map_map];rfl

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.round_computed
#print axioms Paper7.CircuitRace.originals_computed
