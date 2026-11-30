import Paper7.CircuitFeedbackEvaluationOrder
import Paper7.CircuitBlocksLocalGateCheck

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry Placed
open QuadraticVerifier.RankReduction.Physical.GateQueries
variable (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (a r:ℕ)

def primary (i:Fin w):Bool:=privateBit p X b r i || signalBit X a (.inl i)
def owned (t:Fin g):Bool:=decide (gateLabel p X t=b)
def trace:Fin g→Bool:=(table p (altered (owned p X b) (fun t=>signalBit X a (.inr t)))).run (CircuitEncoding.Op.value (primary p X b a r))
def pass (o:Fin g):Bool:= !(List.finRange g).any (fun t=>badRow (owned p X b t) (X (.inr t)) (trace p X b a r t) (signalBit X a (.inr t)) (decide (t=o)))

theorem primary_value (i:Fin w):primary p X b a r i=((splitGraph p X).ownGate b (.input (n:=g) i)).value
    (Sum.elim (chosen p X b r) (assigned p X a)) (fun _=>false):=by
  by_cases pub:X (.inl i)=true
  · have inactive_:=inactive p X b r i (by simp [pub])
    simp only [primary,inactive_,Bool.false_or,Placement.ownGate,splitGraph,pub,dif_pos,Gate.value];rfl
  · have low:=Bool.eq_false_iff.mpr pub
    have zero:=off X a (.inl i) low
    by_cases local_:label p X (.inl i)=b
    · simp [primary,zero,Placement.ownGate,splitGraph,pub,local_,Gate.value,chosen]
    · have inactive_:=inactive p X b r i (by simp [local_])
      simp [primary,zero,inactive_,Placement.ownGate,splitGraph,pub,local_,Gate.value]

theorem trace_eq:trace p X b a r=(splitGraph p X).run p b (assigned p X a) (chosen p X b r):=by
  let P:=splitGraph p X;let A:=assigned p X a;let R:=chosen p X b r;let I:=primary p X b a r
  let c:=fun t:Fin g=>decide (gateLabel p X t≠b);let z:=fun q:QuadraticVerifier.Selected.Sel c=>signalBit X a (.inr q.val)
  have form:altered (owned p X b) (fun t=>signalBit X a (.inr t))=full c z:=by
    funext t;by_cases h:gateLabel p X t=b <;>simp [altered,owned,full,c,z,h]
  change (table p (altered _ _)).run (CircuitEncoding.Op.value I)=P.run p b A R
  rw [form,original];apply QuadraticVerifier.Selected.evaluate_eq
  · intro t cut;have away:gateLabel p X t≠b:=of_decide_eq_true cut
    rw [P.run_eq p b A R t]
    have no_:P.gateOwner t≠b:=away
    by_cases pub:P.exportGate t=true
    · rw [Placement.localGate,if_neg no_,dif_pos pub];rfl
    · rw [Placement.localGate,if_neg no_,dif_neg pub]
      exact off X a (.inr t) (Bool.eq_false_iff.mpr pub)
  · intro t uncut;have home:gateLabel p X t=b:=by by_contra h;exact uncut (decide_eq_true h)
    rw [←Placed.record_eq,P.run_eq p b A R t]
    simp only [Placement.localGate,show P.gateOwner t=b from home,if_true]
    cases eq:Placed.record p t with
    | constant _=>rfl
    | binary _ _ _=>rfl
    | input i=>
      have bit:=primary_value p X b a r i
      by_cases exp:P.exportInput i=true <;>by_cases input:P.inputOwner i=b <;>
        simpa only [I,A,R,P,Placement.ownGate,exp,input,dif_pos,dif_neg,Gate.value] using bit.symm

theorem valid (o:Fin g):pass p X b a r o=true ↔ (splitGraph p X).Patch p o (assigned p X a) b (chosen p X b r):=by
  let P:=splitGraph p X;let V:=trace p X b a r
  have no_:(pass p X b a r o=true)↔∀t:Fin g,P.gateOwner t=b→
      (P.exportGate t=true→V t=signalBit X a (.inr t)) ∧ (t=o→V t=true):=by
    simp only [pass,Bool.not_eq_true',List.any_eq_false,List.mem_finRange,true_implies]
    apply forall_congr';intro t;by_cases home:gateLabel p X t=b
    · change (¬badRow (decide (gateLabel p X t=b)) _ _ _ _=true) ↔ gateLabel p X t=b→_
      simp only [home,decide_true,true_implies];exact row_test _ _ _ _
    · simp only [owned,home,decide_false,badRow,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
      exact ⟨fun _ h=>(home h).elim,fun _=>trivial⟩
  rw [no_];have eq:=trace_eq p X b a r
  constructor
  · intro ok;constructor
    · intro t own pub;exact (congrFun eq t).symm.trans ((ok t own).1 pub)
    · intro own;exact (congrFun eq o).symm.trans ((ok o own).2 rfl)
  · intro ok t own;constructor
    · intro pub;exact (congrFun eq t).trans (ok.1 t own pub)
    · rintro rfl;exact (congrFun eq t).trans (ok.2 own)

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.trace_eq
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.valid

