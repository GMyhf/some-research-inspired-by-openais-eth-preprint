import Paper7.BackdoorPhysicalLeafPortChart
import Paper7.BackdoorPhysicalLeafSolver
import Paper7.BackdoorPhysicalSearchCost

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafPorts
open CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter Placement
open RankReduction RankReduction.Physical

def sourceMachine (F:Family 2) (D:Decider) (a:Fin D.k):=
  EntryExtract.joint (Relay.Chain.output F D.k) (0:Fin 8) (Relay.Chain.machine F D.machine a)

def binary (F:Family 2) (D:Decider) (a:Fin D.k):Decider:=
  TrackChart.binary (b:=5) (chart (front F D a)) (sourceMachine F D a) (begin_ F D a (Fields.word [])).register ⟨0,by omega⟩
def output (F:Family 2) (D:Decider) (a:Fin D.k):Fin (binary F D a).k:=
  TrackPairs.index ((chart (front F D a)).tape.symm (rear F D)) (0:Fin 5)

theorem converted (F:Family 2) (D:Decider) (a:Fin D.k) (x:ReductionLanguages.Input) (t W:ℕ) (ys:List Bool)
    (ran:EntryExtract.File (Relay.Chain.output F D.k) 0 (Relay.Chain.machine F D.machine a)
      (Relay.Chain.boot F a (D.initial x)) t W ys):
    NativeDfsControl.FileCall.Returns (binary F D a) (output F D a) x (Fields.word ys) t W:=by
  let src:=front F D a;let dst:=rear F D;let p:=chart src;let h:=p.tape.symm dst;let M:=sourceMachine F D a;let C:=begin_ F D a x
  have port:p.tape h=dst:=p.tape.apply_symm_apply dst
  have away:h.val≠0:=by intro eq;exact distinct F D a (port.symm.trans ((located src h).2 eq))
  obtain ⟨area,stop,at0,data_⟩:=ran
  apply TrackChart.returned p M _ _ C x (Fields.word ys) h (0:Fin 5) t W (start F D a x) stop _ _ area
  · rw [port];exact at0
  · intro z b;rw [port]
    have coord:p.track h (TrackPairs.index (0:Fin 5) b)=(Placement.Shared.receiver 2 8).slot b:=by
      change (if h.val=0 then Equiv.swap (1:Fin 10) 3 else Equiv.refl _) (TrackPairs.index (0:Fin 5) b)=_
      rw [if_neg away];fin_cases b <;>rfl
    rw [coord];exact data_ z b

theorem dense_count:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀{n:ℕ} (qs:List (Poly n)),
    let W:=A*(n+qs.length+1)^e
    ∃t,t≤2^Relay.degreeRank (reduce n qs)*W ∧ NativeDfsControl.FileCall.Returns D o (LeafFile.dense qs) (Fields.word (LeafFile.outputDigits qs)) t W:=by
  obtain ⟨D,a,A,e,go⟩:=LeafFile.solved
  refine ⟨binary Walsh.Exported.routine D a,output Walsh.Exported.routine D a,A,e,?_⟩
  intro n qs;obtain ⟨t,time,full⟩:=go qs
  exact ⟨t,time,converted Walsh.Exported.routine D a (LeafFile.dense qs) t _ _ full⟩

end Paper7.QuadraticVerifier.BackdoorCount.LeafPorts
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafPorts.converted
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafPorts.dense_count

