import Paper7.NormalBarrierSparseWalshCITapeSeedGrid

/-! From the bare circuit/cap source, enumerate all actual seeds
and then all unmasked and coordinate-flipped channels in the exact
order of the nonadaptive sensing theorem. The output is a standard
binary list of compact affine descriptors. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery TraceSlices Condenser Storage
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers

def flagAt (j:Fin (v+1)) : Option (Fin v) := Fin.cases none some j
theorem flags_eq (v:ℕ) : List.ofFn (@flagAt v)=TapeMeasure.flags v := by
  rw [List.ofFn_succ]
  simp only [flagAt,Fin.cases_zero,Fin.cases_succ,TapeMeasure.flags]

theorem bias_bit (r:Fin (v+1)) (j:Fin v) : RankReduction.Tape.bit (TapeQueries.bias (flagAt r) j)=decide (r.val=j.val+1) := by
  refine Fin.cases ?_ (fun u=>?_) r
  · simp [flagAt,TapeQueries.bias,RankReduction.Tape.bit]
  · by_cases eq_:u=j
    · subst u;simp [flagAt,TapeQueries.bias,unit,RankReduction.Tape.bit]
    · simp [flagAt,TapeQueries.bias,unit,RankReduction.Tape.bit,eq_,show u.val≠j.val from fun e=>eq_ (Fin.ext e)]

abbrev Flagged (t:ℕ) := Σz:Seed t,Fin (z.1.v+1)
def flagCtx {t:ℕ} (z:Flagged t) := Files.pair (seedCtx z.1) (tally z.2.val)
def selectedChannel {t:ℕ} (z:Flagged t) :=
  TapePoint.channel z.1.1.c (z.1.1.lib t)[z.1.2.val] (flagAt z.2)

theorem channel_source (t:ℕ) (tp:0<t) : Computes (@flagCtx t) (TapePoint.descriptor∘selectedChannel) := by
  let s:=@flagCtx t
  let p:=fun z:Flagged t=>z.1.1
  have data:Computes s s:=(copy s).computes
  have origin:Computes s (Origin.source∘p):=data.first.first
  have input:Computes s (fun z=>ExplicitFile.word (p z).c):=origin.first
  have width:=origin.then_ ((B_ t tp).reindex p)
  have matrix:=data.first.then_ ((grid_source t tp).reindex Sigma.fst)
  let index:=fun z:Σr:Flagged t,Fin (p r).n=>Files.pair (s z.1) (tally z.2.val)
  let bias:=fun (z:Flagged t) (i:Fin (p z).n)=>RankReduction.Tape.bit ((prepare (p z).n).project (TapeQueries.bias (flagAt z.2)) i)
  have rn:=origin.then_ (width_.reindex p)
  have bits:Computes index (fun z=>[bias z.1 z.2]):=by
    have info:Computes index index:=(copy index).computes
    have n:=info.first.then_ (rn.reindex Sigma.fst)
    have elem:=plus info.second (rem_ n (const index 2) (fun _=>Nat.zero_lt_succ 1))
    have ordinal:N index (fun z=>z.1.2.val):=info.first.second
    apply (equals ordinal (plus elem (const index 1))).congr;intro z
    change [decide (z.1.2.val=(z.2.val+(p z.1).n%2)+1)]=[bias z.1 z.2]
    apply congrArg List.singleton
    have eq_:=lane_project (p z.1).n z.2 (TapeQueries.bias (flagAt z.1.2))
    exact ((congrArg RankReduction.Tape.bit eq_).trans (bias_bit z.1.2 (lane (p z.1).n z.2))).symm
  have offset:=collect_bits s (fun z=>(p z).n) bias rn bits
  exact input.both (width.both (matrix.both offset))

theorem boxed {α:Type} {s v:α→Word} (p:Computes s v) : Computes s (Scratch.Map.record∘v) :=
  (p.then_ (substitute v (fun b=>[true,b])).computes).append (constant s [false]).computes

theorem collect_source (t:ℕ) (tp:0<t) : Computes Origin.source
    (fun p=>Scratch.Map.media TapePoint.descriptor (TapePoint.family p.c (p.lib t))) := by
  let flags_:=fun (z:Seed t) (i:Fin (z.1.v+1))=> Scratch.Map.record (TapePoint.descriptor (selectedChannel (t:=t) ⟨z,i⟩))
  let channels_:=fun z:Seed t=>(List.ofFn (flags_ z)).flatten
  have raw:Computes (@seedCtx t) (Origin.source∘Sigma.fst):=(copy (@seedCtx t)).computes.first
  have v:=raw.then_ (padded_.reindex Sigma.fst)
  have channels:Computes (@seedCtx t) channels_:=Records.joined_ (@seedCtx t) (fun z:Seed t=>z.1.v+1) flags_ (plus v (const _ 1)) (boxed (channel_source t tp))
  apply (Records.joined_ Origin.source _ (fun p j=>channels_ (⟨p,j⟩:Seed t)) (order_ t) channels).congr;intro p
  let make:=fun (j:Fin (2^(p.degree t))) (f:Option (Fin p.v))=>Scratch.Map.record (TapePoint.descriptor (TapePoint.channel p.c (p.lib t)[j.val] f))
  have seed_row (j:Fin (2^(p.degree t))) : channels_ ⟨p,j⟩=(TapeMeasure.flags p.v).flatMap (make j) := by
    rw [←flags_eq,List.flatMap_def,List.map_ofFn];rfl
  change (List.ofFn (fun j=>channels_ (⟨p,j⟩:Seed t))).flatten=_
  simp only [Scratch.Map.media,Scratch.Map.records,TapePoint.family,TapeMeasure.channels,seeds,
    List.map_flatMap,List.map_map,Function.comp_def]
  rw [show (fun j=>channels_ (⟨p,j⟩:Seed t))=(fun j=>(TapeMeasure.flags p.v).flatMap (make j)) from funext seed_row]
  rw [List.flatMap_assoc]
  simp only [List.flatMap_map,List.ofFn_eq_map]
  rfl

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.collect_source

