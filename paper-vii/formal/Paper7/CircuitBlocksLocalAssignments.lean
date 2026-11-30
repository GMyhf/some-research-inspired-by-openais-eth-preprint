import Paper7.CircuitBlocksLocalPick
import Paper7.QuadraticVerifierPhysicalGateQueries

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF CircuitLanguages.Relativized Placed
open QuadraticVerifier.RankReduction.Physical.GateQueries

variable (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b)

def portBit (Y:Fin (arity O p j)→Bool) (s:Signal w g):Bool:=pick (marks O p j) (w+g) Y (signalOrder s)
def boundaryData (Y:Fin (arity O p j)→Bool) (q:(placement O p).Port):Bool:=portBit O p j Y (signal O p q)
noncomputable def shadow (x:Fin (hidden O p j)→Bool) (i:(placement O p).Priv j):Bool:=x (privateOrder O p j i)

theorem port_off (Y:Fin (arity O p j)→Bool) (s:Signal w g) (off:exported O p s=false):portBit O p j Y s=false:=by
  have h:pinned O p (addr s) j.val=false:=by rw [pin_correct,off];rfl
  unfold portBit pick;exact dif_neg (fun eq=>by change pinned O p (addr s) j.val=true at eq;rw [h] at eq;cases eq)

theorem port_at (Y:Fin (arity O p j)→Bool) (q:(chain O p).incidence j):
    boundaryData O p j Y q.val.1=Y (portOrder O p j q):=by
  unfold boundaryData portBit pick
  have active:marks O p j (signalOrder (signal O p q.val.1)).val=true:=(atBlock O p j q).property
  rw [dif_pos active];rfl

noncomputable def padded (Y:Fin (arity O p j)→Bool):= (placement O p).pad p j (point O p j (fun q=>Y (portOrder O p j q)))
theorem padded_eq (Y:Fin (arity O p j)→Bool):padded O p j Y=boundaryData O p j Y:=by
  classical
  funext q;by_cases hit:(placement O p).Touches p j q
  · let pos:=position O p j ⟨q,hit⟩
    change (if h:(placement O p).Touches p j q then point O p j (fun a=>Y (portOrder O p j a)) ⟨q,h⟩ else false)=_
    rw [dif_pos hit];exact (port_at O p j Y pos).symm
  · have na:¬pinned O p (addr (signal O p q)) j.val=true:=fun yes=>hit (((roster_exact O p q).2 j).mp ((port_correct O p q j).mp yes))
    have missing:¬marks O p j (signalOrder (signal O p q)).val=true:=na
    simp only [padded,Placement.pad,dif_neg hit,boundaryData,portBit,pick,dif_neg missing]

def primaryBit (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool) (i:Fin w):Bool:=
  pick (hiddenBit O p j) w x i || portBit O p j Y (.inl i)

theorem primary_local (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool) (i:Fin w):
    primaryBit O p j Y x i=((placement O p).ownGate j (.input (n:=g) i)).value
      (Sum.elim (shadow O p j x) (boundaryData O p j Y)) (fun _=>false):=by
  let P:=placement O p
  change primaryBit O p j Y x i=(P.ownGate j (.input i)).value _ _
  by_cases vis:P.exportInput i=true
  · have hp:¬hiddenBit O p j i.val=true:=by
      intro h;have first:=((private_bit O p j i).mp h).1;change P.exportInput i=false at first;rw [vis] at first;cases first
    simp only [primaryBit,pick,dif_neg hp,Bool.false_or,Placement.ownGate,dif_pos vis,Gate.value,Sum.elim_inr];rfl
  · have no_:exported O p (.inl i)=false:=Bool.eq_false_iff.mpr vis
    have blank_:=port_off O p j Y (.inl i) no_
    by_cases home:P.inputOwner i=j
    · have hp:= (private_bit O p j i).mpr ⟨no_,home⟩
      simp only [primaryBit,blank_,Bool.or_false,pick,dif_pos hp,Placement.ownGate,dif_neg vis,dif_pos home,Gate.value,Sum.elim_inl];rfl
    · have hp:¬hiddenBit O p j i.val=true:=fun h=>home (((private_bit O p j i).mp h).2)
      simp only [primaryBit,blank_,Bool.or_false,pick,dif_neg hp,Placement.ownGate,dif_neg vis,dif_neg home,Gate.value]

def externalGate (t:Fin g):Bool:=decide (O.gate t≠j)
def forced (Y:Fin (arity O p j)→Bool) (t:Fin g):Option Bool:=if O.gate t=j then none else some (portBit O p j Y (.inr t))

def localValues (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool):Fin g→Bool:=
  (table p (forced O p j Y)).run (CircuitEncoding.Op.value (primaryBit O p j Y x))

theorem local_values (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool):
    localValues O p j Y x=(placement O p).run p j (boundaryData O p j Y) (shadow O p j x):=by
  let P:=placement O p;let A:=boundaryData O p j Y;let X:=shadow O p j x;let I:=primaryBit O p j Y x
  let c:=externalGate O j;let z:=fun q:QuadraticVerifier.Selected.Sel c=>portBit O p j Y (.inr q.val)
  have override_:forced O p j Y=full c z:=by
    funext t;by_cases home:O.gate t=j <;>simp [forced,full,c,externalGate,home,z]
  change (table p (forced O p j Y)).run (CircuitEncoding.Op.value I)=P.run p j A X
  rw [override_,original]
  apply QuadraticVerifier.Selected.evaluate_eq
  · intro t away
    have out:O.gate t≠j:=of_decide_eq_true away
    have step_:=P.run_eq p j A X t;rw [step_]
    change portBit O p j Y (.inr t)=(P.localGate j t (Placed.record p t)).value _ _
    have away_:P.gateOwner t≠j:=out
    by_cases vis:P.exportGate t=true
    · rw [Placement.localGate,if_neg away_,dif_pos vis];rfl
    · have missing:exported O p (.inr t)=false:=Bool.eq_false_iff.mpr vis
      rw [Placement.localGate,if_neg away_,dif_neg vis];exact port_off O p j Y _ missing
  · intro t owned
    have home:O.gate t=j:=by by_contra h;exact owned (decide_eq_true h)
    rw [←Placed.record_eq,P.run_eq p j A X t]
    simp only [Placement.localGate,show P.gateOwner t=j from home,if_true]
    cases eq:Placed.record p t with
    | constant _=>rfl
    | binary _ _ _=>rfl
    | input i=>
      have at_:=primary_local O p j Y x i
      by_cases exp:P.exportInput i=true <;>by_cases own:P.inputOwner i=j <;>
        simpa only [I,A,X,P,Placement.ownGate,exp,own,dif_pos,dif_neg,Gate.value] using at_.symm

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.local_values

