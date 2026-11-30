import Paper7.CircuitLanguageFamilyFileScan
import Paper7.CircuitLanguageWitnessSlice

/-! Copy the data track of a source while the target's occupancy track is set.
Both heads advance in lockstep, so a shorter source automatically contributes
zero bits through the end of the longer target. -/
namespace Paper7.CircuitLanguages.Relativized.Overlay
open WordSimulation.MultiTape Preparation.FamilyFile.Home

def frame (C : Config q k 2) (src dst : Fin k) (n : ℕ):Config 1 k 2:=
  ⟨fun _=>false,fun i=>if i=src ∨ i=dst then n else C.head i,
   fun i z h=>if i=dst ∧ h=0 ∧ 0≤z ∧ z<(n:ℤ) then C.tape src z 0 else C.tape i z h⟩

def advance (src dst : Fin k) (obs : Query 1 k 2→Bool):Action 1 k 2:=
  ⟨fun _=>false,fun i h=>if i=dst ∧ h=0 then obs (.inr (src,0)) else obs (.inr (i,h)),
   fun i=>if i=src ∨ i=dst then 2 else 1⟩

def table (src dst : Fin k) (obs : Query 1 k 2→Bool):Option (Action 1 k 2):=
  if obs (.inr (dst,1)) then some (advance src dst obs) else none

def worker (src dst : Fin k):WordSimulation.MultiTape.Machine 1 k 2:=
  ⟨Vector.ofFn (fun j=>table src dst (decodeKey j))⟩

theorem fetched (src dst : Fin k) (C : Config 1 k 2):(worker src dst).table[code (read C)]=table src dst (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]

theorem observed (C : Config q k 2) (src dst : Fin k) (n : ℕ):
    read (frame C src dst n) (.inr (dst,1))=C.tape dst n 1:=by simp [WordSimulation.MultiTape.read,frame]

theorem update (C : Config q k 2) (src dst : Fin k) (dif:src≠dst) (n : ℕ):
    let S:=frame C src dst n
    applyAction (advance src dst (read S)) S=frame C src dst (n+1):=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;by_cases live:i=src ∨ i=dst <;>simp [frame,advance,live,displacement]
  · funext i z h
    by_cases target:i=dst
    · subst i
      by_cases here:z=(n:ℤ)
      · subst z;fin_cases h <;>simp [frame,advance,WordSimulation.MultiTape.read,dif,Ne.symm dif]
      · change (if z=(frame C src dst n).head dst then _ else _) = _
        rw [if_neg (by simpa only [frame,or_true,ite_true] using here)]
        change (if dst=dst ∧ h=0 ∧ 0≤z ∧ z<(n:ℤ) then _ else _)=(if dst=dst ∧ h=0 ∧ 0≤z ∧ z<((n+1:ℕ):ℤ) then _ else _)
        simp only [show (z<((n+1:ℕ):ℤ))↔z<(n:ℤ) by omega]
    · change (if z=(frame C src dst n).head i then _ else _)=_
      split
      next eq=>subst z;simp [advance,WordSimulation.MultiTape.read,frame,target]
      next=>simp [frame,target]

theorem initial (C : Config q k 2) (src dst : Fin k) (a:C.head src=0) (b:C.head dst=0):
    Sequential.transfer (fun _ : Fin 1=>false) C=frame C src dst 0:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change C.head i=if i=src ∨ i=dst then 0 else C.head i
    split;next h=>rcases h with h|h <;>subst i <;>assumption
    next=>rfl
  · funext i z h;change C.tape i z h=if _ then _ else _
    rw [if_neg (by omega)]

theorem scan (C : Config q k 2) (src dst : Fin k) (dif:src≠dst) (n : ℕ)
    (occupied:∀i<n,C.tape dst i 1=true):
    run (worker src dst) (frame C src dst 0) n=frame C src dst n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step _ (run _ _ n)=_
    rw [ih (fun i hi=>occupied i (by omega))]
    unfold step result
    rw [fetched,table,observed,occupied n (by omega)]
    exact update C src dst dif n

theorem stopped (C : Config q k 2) (src dst : Fin k) (n : ℕ) (end_:C.tape dst n 1=false):
    (worker src dst).table[code (read (frame C src dst n))]=none:=by rw [fetched,table,observed,end_];rfl

end Paper7.CircuitLanguages.Relativized.Overlay
#print axioms Paper7.CircuitLanguages.Relativized.Overlay.scan



