import CertifiedCycleRows

namespace Paper7.DiagonalFrontend.FiberIndexSuccessor
open CertifiedCloneOrder CertifiedCycleRows

/-- On a duplicate-free certified fiber, executable scanning is exactly
ordinal successor, reverting to the root at the last local ordinal. -/
theorem exact (n owner : Nat) (hv : owner<n) (xs : List Nat)
    (nd : xs.Nodup) (i : Nat) (hi : i<xs.length) :
    next n owner xs (n+xs[i]) =
      match xs[i+1]? with
      | some z => n+z
      | none => owner := by
  let a := xs[i]
  let pre := xs.take i
  let tail := xs.drop (i+1)
  have shape : pre++a::tail=xs := by
    change xs.take i ++ xs[i] :: xs.drop (i+1) = xs
    rw [←List.drop_eq_getElem_cons hi,List.take_append_drop]
  have fresh : a ∉ pre := by
    have v : (pre++a::tail).Nodup := shape ▸ nd
    have dis := (List.nodup_append.mp v).2.2
    intro no
    exact dis a no a List.mem_cons_self rfl
  have got := copy_follow n owner a hv pre tail fresh
  rw [shape] at got
  change next n owner xs (n+a) = _
  rw [got]
  cases ht : tail with
  | nil =>
    have z : (xs.drop (i+1))[0]?=none := by change tail[0]? = _; rw [ht]; rfl
    rw [List.getElem?_drop,Nat.add_zero] at z
    rw [z]
  | cons r rs =>
    have z : (xs.drop (i+1))[0]?=some r := by change tail[0]? = _; rw [ht]; rfl
    rw [List.getElem?_drop,Nat.add_zero] at z
    rw [z]

#print axioms exact
end Paper7.DiagonalFrontend.FiberIndexSuccessor
