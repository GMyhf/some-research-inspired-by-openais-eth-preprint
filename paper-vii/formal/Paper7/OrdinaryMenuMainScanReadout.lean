import Paper7.OrdinaryMenuPaddedOwnedReadout
import Paper7.MainMarkedScan

/-! One actual public measurement tuple gives one owned jet. The first
representative search and the complete second pass are the original scans.
The group polynomial is their real accumulated value, so its readout does
not replace a measurement tuple by an enumeration of all assignments. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.MainScanReadout
open MainScan HeavyWords TwoPrinted
open scoped Classical BigOperators Polynomial

variable {N u J : ℕ} {A R : Type} [Fintype A] [DecidableEq A] [Field R]
  {W M : A→Type} [∀g,Fintype (W g)] [∀g,DecidableEq (W g)]
  [∀g,Fintype (M g)] [∀g,DecidableEq (M g)]
  (owner : Ports N→Word u A) (coord : Fin (u+1))
  (order : ∀g,Enumeration (W g)) (mu : ∀g,W g→M g)
  (allowed : ∀g,Finset (W g))
  (localValue : (g : A)→Words W→({p : Ports N // owner p coord=g}→Bool)→Polynomial R)
  (weight : Fin J→R) (y : Words M)

def factors (x : Ports N→Bool) (g : A) (z : Words W) : Polynomial R :=
  localValue g z (fun p=>x p.val)

def jet : OwnedReadout.Jet owner R J :=
  if live : ∀g,(first order mu y g).1.isSome then
    { coord:=coord
      weight:=weight
      group:=fun g input=>
        (accumulate (fun row=>decide (mu g row=y g ∧ row∈allowed g))
          (fun row=>localValue g
            (Function.update (fun h=>(first order mu y h).1.get (live h)) g row) input)
          (order g).rows).1 }
  else
    { coord:=coord
      weight:=fun _=>0
      group:=fun _ _=>0 }

omit [∀g,Fintype (W g)] [∀g,Fintype (M g)] in
theorem actual_tuple (x : Ports N→Bool) :
    OwnedReadout.jetValue owner (jet owner coord order mu allowed localValue weight y) x=
      JetEntrances.read weight
        (tupleScan order mu allowed (factors owner coord localValue x) y).1 := by
  by_cases live : ∀g,(first order mu y g).1.isSome
  · unfold jet
    rw [dif_pos live]
    unfold tupleScan
    rw [dif_pos live]
    rfl
  · unfold jet
    rw [dif_neg live]
    simp [OwnedReadout.jetValue,tupleScan,live,JetEntrances.read]

end Paper7.OrdinaryMenuCore.Padded.MainScanReadout
#print axioms Paper7.OrdinaryMenuCore.Padded.MainScanReadout.jet
#print axioms Paper7.OrdinaryMenuCore.Padded.MainScanReadout.actual_tuple
