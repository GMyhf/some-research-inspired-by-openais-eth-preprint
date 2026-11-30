import Paper7.NormalBarrierSparseWalshCITapeTrimRows
import Paper7.NormalBarrierSparseWalshCITapeWinnerFile

/-! The actual numerical order is already nonincreasing in coefficient
magnitude. Its prefix is a valid k-term threshold for the contraction
lemma, including arbitrary ties and stored zeros. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TrimRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ModelProjection SparseRounds
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem rank_value {t:ℕ} (r:Row t):TypedSort.value (R r.p t) (key r)=rev r := by
  rw [key,TypedSort.numeric,Nat.mod_eq_of_lt];unfold rev;have pos:=Nat.two_pow_pos (R r.p t);omega
theorem ranked_desc {I:Type} (f:I→Word) (mag:I→ℕ) (xs:List I) (w:ℕ)
    (eq_:∀x,TypedSort.value w (f x)=2^w-1-mag x) (fit:∀x,mag x<2^w):
    (TypedSort.order f xs w).Pairwise (fun a b=>mag b≤mag a) := by
  apply (TypedSort.increasing f xs w).imp
  intro a b h;rw [eq_ a,eq_ b] at h;have ha:=fit a;have hb:=fit b;omega
theorem decreasing {t:ℕ} (c:Case t):c.order.Pairwise (fun i j=>(c.val j).natAbs≤(c.val i).natAbs) := by
  apply ranked_desc (key∘c.job) (fun i=>(c.val i).natAbs) c.xs (R c.p t)
  · intro x;exact rank_value (c.job x)
  · intro x;exact room (c.job x)
theorem stable {t:ℕ} (c:Case t):Largest.sorted (fun i=>(c.val i).natAbs) c.order=c.order :=
  List.mergeSort_of_sorted ((decreasing c).imp (fun h=>decide_eq_true h))
def Case.entries {t:ℕ} (c:Case t):ModelProjection.Entries c.p:=c.kept.map (fun x=>(x,c.val x))
theorem length {t:ℕ} (c:Case t):c.entries.length≤c.p.k:=by rw [Case.entries,List.length_map,Case.kept,List.length_take];exact min_le_left .. 
theorem represents {t:ℕ} (c:Case t) (un:c.xs.Nodup):
    ModelProjection.read c.entries=Decoding.pruned c.p.k c.order c.val := by
  have unique:c.order.Nodup:=(TypedSort.perm _ _ _).nodup_iff.mpr un
  have take_:c.kept.Nodup:=(List.take_sublist _ _).nodup unique
  funext i;refine (KeyedSums.uniqueSum c.kept take_ c.val i).trans ?_
  letI : DecidableEq (X c.p.v):=Classical.decEq _
  unfold Decoding.pruned Decoding.keep Largest.top;rw [stable c]
  by_cases pos:i∈c.kept
  · rw [if_pos pos];symm;apply if_pos;exact List.mem_toFinset.mpr pos
  · rw [if_neg pos];symm;apply if_neg;intro h;exact pos (List.mem_toFinset.mp h)
theorem fit_trial (m:Model) (t:ℕ) (s:Fin (seeds m.p t)) (x:X m.p.v):(m.trial t s x).natAbs<2^(K m.p t) := by
  let v:=target m.p.c;let y:=ModelProjection.read m.xs
  have vlim:Decoding.l1 v≤M m.p:=Decoder.bounded_norm _ m.p.v (walsh_bound _)
  have near:Decoding.dist v y≤M m.p:=m.near
  have total:Decoding.l1 (m.trial t s)≤Decoding.l1 v+2*Decoding.dist v y:=Decoding.trial_norm _ _ _ _ _ _
  have at_:=Decoding.point_mass (m.trial t s) x
  have positive:0≤M m.p:=by unfold M;positivity
  have limit:|m.trial t s x|≤4*M m.p:=by omega
  apply fits_norm (p:=m.p) (t:=t);exact limit.trans_eq (by dsimp only [M];rw [pow_add];ring)
def chosen (m:Model) (t:ℕ):Case t:=⟨m.p,(SurvivingRows.chosen m t).map Prod.fst,
   m.trial t (ScoreWinner.winner m t),fit_trial m t _,by
     intro e;exact SurvivingRows.nonempty m t _ (List.map_eq_nil_iff.mp e)⟩
theorem input (m:Model) (t:ℕ):SurvivingRows.data t (SurvivingRows.chosen m t)=(chosen m t).input := by
  unfold SurvivingRows.data Case.input Case.jobs
  apply congrArg Scratch.Map.records;simp only [List.map_map]
  change ((SurvivingRows.chosen m t).map _)=(((SurvivingRows.chosen m t).map Prod.fst).map _)
  rw [List.map_map];apply List.map_congr_left;intro e he
  have z:=SurvivingRows.value m t (ScoreWinner.winner m t) e he
  rcases e with ⟨x,v⟩;change v=m.trial t (ScoreWinner.winner m t) x at z;subst v;rfl
theorem output (m:Model) (t:ℕ):(chosen m t).answer=SurvivingRows.data t (chosen m t).entries:=by
  simp only [Case.answer,SurvivingRows.data,Case.entries,List.map_map];rfl
theorem stepRun (t:ℕ) (tp:0<t):LinearPipeline.Stage Model.source (fun m=>m.input t) (fun m=>SurvivingRows.data t (chosen m t).entries):=
  LinearPipeline.trans (SurvivingRows.machine t tp) (LinearPipeline.specialize (TrimRows.stage t tp)
    (fun (m:Model)=>chosen m t) (fun _=>rfl) (fun m=>(input m t).symm) (fun m=>output m t))
end Paper7.NormalBarrier.SparseWalshCI.TrimRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.TrimRows.represents
#print axioms Paper7.NormalBarrier.SparseWalshCI.TrimRows.stepRun

