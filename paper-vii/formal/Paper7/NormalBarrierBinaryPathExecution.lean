import Paper7.NormalBarrierBinaryPathHistoryBounds
import Paper7.NormalBarrierBinaryPathRootMachine
import Paper7.NativeDfsOriginalRate
/-! Supply the actual B_{1,1} entry implementation to the original
ordinary root. Under its standard history bounds the same callback
also enters Appendix D's timed root at exactly the printed scale and
valence. The returned one-bit files have the original one-sided rates. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle Geometry QuadraticVerifier
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem positive_wire_budget (x:Experiment) (h:0<x.a.graph.E+x.a.width):
    x.graph.E≤44*(x.a.graph.E+x.a.width):=by
  have actual:=x.job.size
  change x.graph.E≤22*(x.a.graph.E+x.a.width+1) at actual
  omega
theorem direct:
    ∃Z:Decider,∃o:Fin Z.k,∃A a C c:ℕ,∀x:Experiment,
      let P:=A*(extent x+1)^a
      let R:=C*(x.graph.source.length+1)^c
      ∃t≤(2^x.graph.E+1)*(R+784*(x.graph.V+x.graph.H+1)*((2^hiddenBound x+1)*P)),
        FileCall.Returns Z o (Fields.word x.graph.source) (Fields.word [RankReduction.Tape.bit (realTrial x.q x.coins)]) t (R+256*P):=by
  obtain ⟨D,d,A,a,entries⟩:=valid
  obtain ⟨Z,o,C,c,run⟩:=Direct.ordinary D d
  refine ⟨Z,o,A,a,C,c,fun x=>?_⟩
  have done_:=run (sourceProblem x) _ _ (entries x)
  rw [answer] at done_
  exact done_
theorem accelerated (L:ℕ):
    ∃Z:Decider,∃o:Fin Z.k,∃A a C c K:ℕ,∀x:Experiment,History.RootBounds x.graph L→
      let P:=A*(extent x+1)^a
      let R:=C*(x.graph.source.length+1)^c
      ∃t:ℕ,(t:ℝ)≤(R:ℝ)*((2^hiddenBound x+1)*P+1:ℕ)*Rate.gain K x.graph.s x.graph.delta ∧
        FileCall.Returns Z o (Fields.word x.graph.source) (Fields.word [RankReduction.Tape.bit (realTrial x.q x.coins)]) t (R+4096*P):=by
  obtain ⟨D,d,A,a,entries⟩:=valid
  obtain ⟨Z,o,C,c,K,run⟩:=History.timed D d L 1
  refine ⟨Z,o,A,a,C,c,K,fun x root=>?_⟩
  have cap:x.graph.p≤1*(x.graph.s+1):=by change 1≤1*(_+1);omega
  have done_:=run (sourceProblem x) _ _ root cap (entries x)
  rw [answer] at done_
  exact done_
theorem original_rate:
    ∃Z:Decider,∃o:Fin Z.k,∃A a C c K:ℕ,∀x:Experiment,
      (∀u,(BitPath.ports x.q.host.endpt u).card≤x.a.graph.delta)→
      x.a.graph.delta≤max 3 x.a.graph.E→
      let P:=A*(extent x+1)^a
      let R:=C*(x.graph.source.length+1)^c
      ∃t:ℕ,(t:ℝ)≤(R:ℝ)*((2^hiddenBound x+1)*P+1:ℕ)*Rate.gain K x.graph.s x.graph.delta ∧
        FileCall.Returns Z o (Fields.word x.graph.source) (Fields.word [RankReduction.Tape.bit (realTrial x.q x.coins)]) t (R+4096*P):=by
  obtain ⟨Z,o,A,a,C,c,K,run⟩:=accelerated 1
  exact ⟨Z,o,A,a,C,c,K,fun x old size=>run x (root_bounds x.job x.directory old size)⟩
def withTape (x:Experiment) (c:Coins x.a.width):Experiment:={x with coins:=c}
def hit (x:Experiment):=Finset.univ.filter (fun c:Coins x.a.width=>(sourceProblem (withTape x c)).answer=[true])
def miss (x:Experiment):=Finset.univ.filter (fun c:Coins x.a.width=>(sourceProblem (withTape x c)).answer=[false])
theorem one (x:StatePath.Bit):RankReduction.Tape.bit x=true ↔ x≠0:=by
  rcases field_zero_or_one x with h|h <;>rw [h] <;>decide
theorem zero (x:StatePath.Bit):RankReduction.Tape.bit x=false ↔ x=0:=by
  rcases field_zero_or_one x with h|h <;>rw [h] <;>decide
theorem hits (x:Experiment):hit x=winning x.q:=by
  ext c;simp only [hit,winning,Finset.mem_filter,Finset.mem_univ,true_and,answer,List.cons.injEq,and_true]
  exact one _
theorem misses (x:Experiment):miss x=losing x.q:=by
  ext c;simp only [miss,losing,Finset.mem_filter,Finset.mem_univ,true_and,answer,List.cons.injEq,and_true]
  exact zero _
theorem empty (x:Experiment) (none_:∀A,(OwnedLocals.extensions x.a.model A).card=0):
    ∀c:Coins x.a.width,(sourceProblem (withTape x c)).answer=[false]:=by
  intro c;rw [answer]
  exact congrArg List.singleton ((zero _).mpr (sound x.q x.separate none_ c))
theorem sound_witness (x:Experiment) (W:Finset (Finset (Fin x.a.width)))
    (reject:∀A∉W,(OwnedLocals.extensions x.a.model A).card=0)
    (reported:(sourceProblem x).answer=[true]):W.Nonempty:=by
  by_contra no
  have z:∀A,(OwnedLocals.extensions x.a.model A).card=0:=fun A=>reject A (fun h=>no ⟨A,h⟩)
  have missed:(sourceProblem x).answer=[false]:=empty x z x.coins
  rw [reported] at missed
  cases missed
theorem rates_ (x:Experiment) (W:Finset (Finset (Fin x.a.width))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (OwnedLocals.extensions x.a.model A).card)
    (reject:∀A∉W,(OwnedLocals.extensions x.a.model A).card=0):
    Fintype.card (Coins x.a.width)≤4*(hit x).card ∧
    64*(Fintype.piFinset (fun _:Fin 3=>miss x)).card≤27*Fintype.card (Fin 3→Coins x.a.width) ∧
    2*(Fintype.piFinset (fun _:Fin 3=>miss x)).card<Fintype.card (Fin 3→Coins x.a.width):=by
  rw [hits,misses];exact x.gain W yes odd reject
end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.direct
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.accelerated
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.original_rate
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.rates_
