import T2OuterDispatchGreedyWhole02

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds
open NativeDfsControl.Exchange.Controller
open SharpETH.Compact.NativeIncidenceEnvelope (Query)

structure GreedyTariff where
  J : Nat
  f : Nat
  A : Nat
  a : Nat
  B : Nat
  b : Nat
  C : Nat
  c : Nat
  K : Nat
  h : Nat
  V : Nat
  e : Nat

def GreedyTariff.body {k : Nat} (s : GreedyPlan k) (j i : Nat) :=
  render (s.table.w+1) (s.table.n+1) s.limit (s.cs j).body (s.score j) s.top i

def GreedyTariff.trialRetire {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) (j : Nat) : Nat :=
  R.B * (((body s j 0).encode).length+((body s j s.limit).encode).length+1)^R.b

def GreedyTariff.trialAdapter {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) (j i : Nat) : Nat :=
  R.J * ((body s j i).request.length+1)^R.f

def GreedyTariff.trialPrep {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) (j i : Nat) : Nat :=
  R.A * ((false::(body s j i).encode).length+(s.table.n+1)+1)^R.a

def GreedyTariff.roundPrep {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) (j : Nat) : Nat :=
  R.C * ((false::(s.cs j).encode).length+(body s j s.limit).encode.length+1)^R.c

def GreedyTariff.boot {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) : Nat :=
  R.K * ((s.cs 0).encode.length+(s.cs (3*s.table.n)).encode.length+1)^R.h

def GreedyTariff.finalPrep {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) : Nat :=
  R.V * ((s.cs (3*s.table.n)).encode.length+1)^R.e

def GreedyTariff.clock {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) (T : Nat → Nat → Nat)
    (F : Nat) : Nat :=
  R.boot s + spent (fun j=>(s.cs j).encode)
    (fun j=>R.roundPrep s j+(R.trialRetire s j+
      spent (fun i=>(body s j i).encode)
        (fun i=>R.trialPrep s j i+(R.trialAdapter s j i+1+T j i)) s.limit)) (3*s.table.n) +
    1 + (R.finalPrep s+1+F)

def GreedyTariff.room {k : Nat} (R : GreedyTariff) (s : GreedyPlan k) (W : Nat → Nat → Nat)
    (F : Nat) : Nat :=
  max (max (R.boot s) (spaceAt (fun j=>(s.cs j).encode)
    (fun j=>R.roundPrep s j + max (R.trialRetire s j)
      (spaceAt (fun i=>(body s j i).encode)
        (fun i=>R.trialPrep s j i+max (R.trialAdapter s j i) (W j i)) s.limit)) (3*s.table.n)))
    (max (R.finalPrep s) F)

#print axioms GreedyTariff.clock
#print axioms GreedyTariff.room
end SharpETH.GeneralSender.ClauseBank
