import Paper7.NormalBarrierExtensionCoins
import Paper7.NormalBarrierExtensionTrial
import Paper7.NormalBarrierOwnedProbability
/-! The whole field-word reader, sampled fixed-seed experiment and one-sided
bounds refer to the same original input. A failed rejection row yields false. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsActive NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordClass.Physical OwnedTemplateFiles
open scoped Classical BigOperators
attribute [local irreducible] Prints

theorem Source.evaluates (a:Source) (z:Fin a.width→a.K):
    FieldBridge.literal a.n (NativeNetwork.contraction (a.physical z).input.problem)=OwnedLocals.contract a.model z:=by
  let F:=(FieldBridge.literal a.n).toRingHom
  have initial : NativeNetwork.contraction (a.physical z).input.problem=OwnedLocals.contract a.model (a.weight z):=
    a.contraction (a.weight z) (a.physical z).input.native (a.entry z)
  refine (congrArg F initial).trans ?_
  unfold OwnedLocals.contract;rw [map_sum];apply Finset.sum_congr rfl;intro σ _
  rw [map_prod];apply Finset.prod_congr rfl;intro i _
  rw [map_entry];change OwnedLocals.entry _ (fun j=>FieldBridge.literal a.n ((FieldBridge.literal a.n).symm (z j))) _ _=_
  simp only [RingEquiv.apply_symm_apply]

theorem Trial.read_hit (q:Trial):true∈q.answer ↔ OwnedLocals.contract q.host.model q.z≠0:=by
  rw [←q.host.evaluates q.z]
  let x:=NativeNetwork.contraction (q.host.physical q.z).input.problem
  have spell:q.answer=(FieldModulus.encoding q.host.n).code (FieldBridge.literal q.host.n x):=FieldBridge.complete_bytes q.host.n _
  rw [spell];exact (FieldModulus.encoding q.host.n).nonzero _

def Coin.verdict (q:Coin):Bool:=Sampling.trial (OwnedLocals.hit q.host.model) q.seed

theorem Coin.from_bits (q:Coin): (if q.ok then decide (true∈q.point.answer) else false)=q.verdict:=by
  unfold Coin.verdict Sampling.trial
  by_cases h:q.ok
  · rw [if_pos h]
    have raw:∀i,Sampling.first (q.seed i)≠none:=h
    rw [dif_pos raw]
    change decide (true∈q.point.answer)=decide (OwnedLocals.contract q.host.model q.value≠0)
    by_cases yes:true∈q.point.answer
    · exact (decide_eq_true yes).trans (decide_eq_true (q.point.read_hit.mp yes)).symm
    · exact (decide_eq_false yes).trans (decide_eq_false (mt q.point.read_hit.mpr yes)).symm
  · rw [if_neg h]
    have raw:¬∀i,Sampling.first (q.seed i)≠none:=h
    rw [dif_neg raw]

theorem flag_has_true {α:Type} {src out:α→Word} (p:Prints src out):Flag src (fun x=>decide (true∈out x)):=by
  have f:=p.then_ (substitute out (fun b=>if b then [true] else []))
  apply (f.ifEmpty (constant _ [false]) (constant _ [true])).congr
  intro x;change (if (Sampling.File.ones (out x)).length=0 then _ else _)=[decide (true∈out x)]
  simp only [Sampling.File.zero];by_cases h:true∈out x <;>simp [h]

structure Experiment (C:ℕ) where
  coin:Coin
  hidden:ℕ
  feasible:∀i,coin.host.hidden i≤hidden
  geom:History.RootBounds coin.host.base C
abbrev Experiment.given (a:Experiment C):Given C:=⟨a.coin.point,a.hidden,a.feasible,a.geom⟩
abbrev Experiment.file (a:Experiment C):=a.coin.file
abbrev Experiment.out (a:Experiment C):=[a.coin.verdict]
abbrev Experiment.gas (K:ℕ) (a:Experiment C):=a.given.gas K

theorem Experiment.machine (C:ℕ):∃K:ℕ,DensePacketRing.Timed (Experiment.file (C:=C)) Experiment.out (Experiment.gas K):=by
  obtain ⟨K,_,run_⟩:=Given.complete C
  let gas:=Experiment.gas (C:=C) K
  have pos (a:Experiment C):0<gas a:=Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive ..)
  have value:DensePacketRing.Timed Experiment.file (fun a:Experiment C=>a.coin.point.answer) gas:=
    DensePacketRing.Timed.pre (Coin.point_file.reindex Experiment.coin) (run_.reindex Experiment.given) pos
  let after:=fun a:Experiment C=>pair a.coin.point.answer a.file
  have ready:Flag after (fun a=>decide a.coin.ok):=(copy after).second.then_ (Coin.success_flag.reindex Experiment.coin)
  have hit:Flag after (fun a=>decide (true∈a.coin.point.answer)):=flag_has_true (copy after).first
  have finish:Prints after Experiment.out:=by
    apply (NativeDfsLeaf.MaskFile.choose ready hit (constant after [false])).congr;intro a
    by_cases h:a.coin.ok <;> simpa [h] using congrArg (fun b=>[b]) (a.coin.from_bits)
  exact ⟨K,value.after finish.computes pos⟩

theorem Source.field_size (a:Source):2*a.width+1≤Fintype.card a.K:=by
  rw [FieldModulus.cardinality,Nat.sub_add_cancel (FieldParameters.positive ..)];exact FieldParameters.field_room ..

set_option maxHeartbeats 800000 in
theorem Source.random_hits (a:Source) (W:Finset (Finset (Fin a.width))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (OwnedLocals.extensions a.model A).card) (reject:∀A∉W,(OwnedLocals.extensions a.model A).card=0):
    let miss:=Finset.univ.filter (fun seed:Sampling.Seed (K:=a.K) a.width (Sampling.drawBudget a.width)=>(Coin.mk a seed).verdict=false)
    2*(Fintype.piFinset (fun _:Fin 3=>miss)).card<Fintype.card (Fin 3→Sampling.Seed (K:=a.K) a.width (Sampling.drawBudget a.width)):=by
  letI:CharP a.K 2:=charP_of_injective_algebraMap (algebraMap (ZMod 2) a.K).injective 2
  dsimp only [Coin.verdict]
  exact OwnedLocals.sampled_three (K:=a.K) a.model W yes odd reject a.field_size

theorem Source.one_sided (a:Source) (empty:∀A,(OwnedLocals.extensions a.model A).card=0)
    (s:Sampling.Seed (K:=a.K) a.width (Sampling.drawBudget a.width)):(Coin.mk a s).verdict=false:=by
  letI:CharP a.K 2:=charP_of_injective_algebraMap (algebraMap (ZMod 2) a.K).injective 2
  dsimp only [Coin.verdict]
  exact OwnedLocals.sampled_one_sided (K:=a.K) a.model empty _ _
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Experiment.machine
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Source.random_hits
