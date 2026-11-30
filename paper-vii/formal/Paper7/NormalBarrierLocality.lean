import Paper7.NormalBarrierWiring
import Paper7.NormalBarrierStateChain

/-! Boolean entries of the attached physical host and their exact
two-ended port locality. Sites can be evaluated from incident ports
alone, even when public witness weights depend on the chosen seed. -/

noncomputable section
namespace Paper7.NormalBarrier.BitPath
open scoped BigOperators
open Fingerprint StatePath Module
variable {E S K:Type*} [Field K] [Algebra Bit K] {w b e:ℕ}

abbrev Assignment (E:Type*) (w b:ℕ) := Edge E w (groups w b) b→Bool

def inputBit (H:Host E S w) (y:Assignment E w b) (a:E) : Bool→Bool
  | false => y (old a)
  | true => (wireAt H a).elim (y (old a)) (fun i => y (stub i))

def oldPorts (H:Host E S w) (y:Assignment E w b) (s:S) : Local H.endpt s := fun a side _ => inputBit H y a side

def state (y:Assignment E w b) (j:Fin (groups w b+1)) : State b := fun h => y (bundle j h)

def signal (H:Host E S w) (B:Basis (Fin e) Bit K) (room:e≤2^b) (u:Fin e)
    (outBit:K→ₗ[Bit]Bit) (z:Fin w→K) (y:Assignment E w b) : Site S w (groups w b)→Bit
  | .inl s => if H.table s (oldPorts H y s) then 1 else 0
  | .inr (.inl i) => if y (old (H.wire i))=y (stub i) ∧ y (old (H.wire i))=y (copy i) then 1 else 0
  | .inr (.inr (.inl j)) =>
    entry B room (multiplier z (fun i => y (copy i)) j) (state y j.castSucc) (state y j.succ)
  | .inr (.inr (.inr false)) => if state y 0=initial room u then 1 else 0
  | .inr (.inr (.inr true)) => outBit (basisValue B room (state y (Fin.last _)))

theorem signal_local (H:Host E S w) (distinct:Function.Injective H.wire) (B:Basis (Fin e) Bit K)
    (room:e≤2^b) (u:Fin e) (outBit:K→ₗ[Bit]Bit) (z:Fin w→K)
    (y y':Assignment E w b) (s:Site S w (groups w b))
    (agree:∀a side,endpoint H a side=s→y a=y' a) :
    signal H B room u outBit z y s=signal H B room u outBit z y' s := by
  rcases s with s|i|j|side
  · have same : oldPorts H y s=oldPorts H y' s := by
      funext a side incident
      cases side with
      | false => exact agree (old a) false (congrArg prior incident)
      | true =>
        cases eq:wireAt H a with
        | none =>
          have val := agree (old a) true (by simpa [endpoint,eq] using congrArg (prior (w := w) (m := groups w b)) incident)
          simpa [oldPorts,inputBit,eq] using val
        | some i =>
          have named := wireAt_sound H eq
          have val := agree (stub i) true (by simpa [endpoint,named] using congrArg (prior (w := w) (m := groups w b)) incident)
          simpa [oldPorts,inputBit,eq] using val
    simp only [signal,same]
  · have a := agree (old (H.wire i)) true (by simp [endpoint,wireAt_named H distinct])
    have d := agree (stub i) false rfl
    have c := agree (copy i) false rfl
    simp only [signal,a,d,c]
  · have f : multiplier z (fun i => y (copy i)) j=multiplier z (fun i => y' (copy i)) j := by
      apply Finset.prod_congr rfl
      intro i hin
      dsimp only
      rw [agree (copy i) true (congrArg gate (Finset.mem_filter.mp hin).2)]
    have first : state y j.castSucc=state y' j.castSucc := by
      funext h; exact agree (bundle j.castSucc h) true (after_cast j)
    have next : state y j.succ=state y' j.succ := by
      funext h; exact agree (bundle j.succ h) false (before_succ j)
    simp only [signal,f,first,next]
  · cases side with
    | false =>
      have first : state y 0=state y' 0 := by
        funext h; exact agree (bundle 0 h) false before_zero
      simp only [signal,first]
    | true =>
      have last : state y (Fin.last _)=state y' (Fin.last _) := by
        funext h; exact agree (bundle (Fin.last _) h) true (after_last _)
      simp only [signal,last]

/-- Fill free global bits by zero when converting an incident tuple to
a whole edge assignment. Port locality proves that this choice is immaterial. -/
def assembled {A T:Type*} (ends:A→Bool→T) (s:T) (ports:Local ends s) (a:A) : Bool := by
  classical exact if h:∃side,ends a side=s then ports a h.choose h.choose_spec else false

theorem assembled_incident {A T:Type*} (ends:A→Bool→T) (s:T) (y:A→Bool) (a:A) (side:Bool) (h:ends a side=s) :
    assembled ends s (localBit ends y s) a=y a := by
  classical simp [assembled,localBit,show ∃side,ends a side=s from ⟨side,h⟩]

def network (H:Host E S w) (B:Basis (Fin e) Bit K) (room:e≤2^b) (u:Fin e)
    (outBit:K→ₗ[Bit]Bit) (z:Fin w→K) : Host (Edge E w (groups w b) b) (Site S w (groups w b)) 0 where
  endpt := endpoint H
  table s ps := decide (signal H B room u outBit z (assembled (endpoint H) s ps) s≠0)
  wire := Fin.elim0
  side := Fin.elim0

theorem network_entry (H:Host E S w) (distinct:Function.Injective H.wire) (B:Basis (Fin e) Bit K)
    (room:e≤2^b) (u:Fin e) (outBit:K→ₗ[Bit]Bit) (z:Fin w→K) (y:Assignment E w b) (s:Site S w (groups w b)) :
    let N := network H B room u outBit z
    (if N.table s (localBit N.endpt y s) then (1:Bit) else 0)=signal H B room u outBit z y s := by
  have loc := signal_local H distinct B room u outBit z (assembled (endpoint H) s (localBit (endpoint H) y s)) y s
    (assembled_incident (endpoint H) s y)
  dsimp only [network]
  rw [loc]
  generalize signal H B room u outBit z y s=v
  fin_cases v <;> decide

end Paper7.NormalBarrier.BitPath

#print axioms Paper7.NormalBarrier.BitPath.network_entry
