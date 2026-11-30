import Paper7.NormalBarrierSparseWalshCITapeWinner
import Paper7.NormalBarrierSparseWalshCITapeSurvivingRows
import Paper7.NormalBarrierSparseWalshCITapeBroadcast

/-! Broadcast the computed minimum seed to its trial dictionary.
Rows of that seed lose the trial label and become ordinary current-model
records; all other rows are discarded on the physical tape. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.SurvivingRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ModelProjection SparseRounds ScoreWinner
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def untag (r:Term):Term:={r with tag:=[]}
def write_ (t:ℕ) (key:Word) (r:Term):=if key=Files.pair r.p.source r.tag then Scratch.Map.record (ModelProjection.file t (untag r)) else []
theorem local_ (t:ℕ):Computes (fun a:Word×Term=>Files.pair a.1 (ModelProjection.file t a.2)) (fun a=>write_ t a.1 a.2) := by
  let s:=fun a:Word×Term=>Files.pair a.1 (ModelProjection.file t a.2)
  have h:Computes s s:=(Files.copy s).computes
  have k:Computes s (fun a=>Files.pair a.2.p.source a.2.tag):=h.second.first.first
  have old:Computes s (fun a=>ModelProjection.file t (untag a.2)):=
    (((k.first.both (constant s []).computes).both h.second.first.second).both h.second.second)
  apply (Loops.choose (MeasurementVector.equal_ h.first k) (TapeGroup.boxed old) (constant s []).computes).congr
  intro a;simp only [write_,Function.comp_apply,decide_eq_true_eq]

def data {p:Origin} (t:ℕ) (xs:Entries p):=Scratch.Map.records ((xs.map (ModelProjection.term [])).map (ModelProjection.file t))
theorem filtered {p:Origin} (t:ℕ) (s:Fin (seeds p t)) (xs:List (TrialRows.Key p t×ℤ)):
    (xs.map ScoringRows.item).flatMap (write_ t (label p t s))=data t (ScoringRows.selected s xs) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rcases a with ⟨⟨j,x⟩,z⟩
    by_cases e:j=s
    · subst j;rw [ScoringRows.selected,if_pos rfl,List.map_cons,List.flatMap_cons,ih]
      change (if label p t s=label p t s then _ else _)++_=_
      rw [if_pos rfl];rfl
    · rw [ScoringRows.selected,if_neg e,List.map_cons,List.flatMap_cons,ih]
      change (if label p t s=label p t j then _ else _)++_=_
      rw [if_neg (fun h=>e ((label_injective p t h).symm)),List.nil_append]
def chosen (m:Model) (t:ℕ):=survivor m t (winner m t)
theorem machine (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>data t (chosen m t)) := by
  let s:=Model.source
  let tag:=fun m:Model=>label m.p t (winner m t)
  let rs:=fun m:Model=>(ScoringRows.evaluating m t).terms
  have root:Computes s (Origin.source∘Model.p):=(Files.copy s).computes
  have cap:=ResidualRows.termWidth t root (root.then_ ((order_ t).reindex Model.p))
  have lw:=ScoreWinner.labelWidth t root
  have small:MarkedRows.compact s (fun m=>tag m::(rs m).map (ModelProjection.file t)):=by
    apply MarkedRows.bounded (plus lw cap);intro m w hw;rcases List.mem_cons.mp hw with eq_|rest
    · subst w;rw [show (tag m).length=tagSize m.p t from label_size ..];exact Nat.le_add_right ..
    · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp rest
      obtain ⟨c,_,rfl⟩:=List.mem_map.mp hr
      rw [ResidualRows.term_size];change ResidualRows.termSize m.p t (Numbers.cell _ _).length≤_
      rw [cell_size];exact Nat.le_add_left ..
  have right:=LinearPipeline.specialize (SparseRounds.candidates t tp) id (fun _=>rfl) (fun _=>rfl) (fun m=>ScoringRows.candidate_format m t)
  have together:=LinearPipeline.append (ScoreWinner.machine t tp) right
  have scan:=Broadcast.stage s id (ModelProjection.file t) (write_ t) tag rs (local_ t) small
  exact LinearPipeline.trans together (LinearPipeline.specialize scan id (fun _=>rfl) (fun _=>rfl)
    (fun m=>filtered t (winner m t) (m.candidates t)))
end Paper7.NormalBarrier.SparseWalshCI.SurvivingRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.SurvivingRows.machine

