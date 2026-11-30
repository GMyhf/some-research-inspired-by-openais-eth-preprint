import CompactGraphRows
import FullCloneCertificate

namespace Paper7.DiagonalFrontend.NativeOriginalPrefix
open CompactGraphRows ChronologicalClone FullCloneCertificate
abbrev Port := Nat×Nat×Bool×Bool
abbrev Lit := Nat×Nat×Bool

def emit (vars start : Nat) (rs : List Lit) : List Port :=
  (rs.zipIdx start).flatMap (fun (r,j)=>occurrenceRows vars r j)

theorem even_index (v start : Nat) (rs : List Lit) (i : Nat) (r : Lit)
    (h : rs[i]?=some r) :
    (emit v start rs)[2*i]?=some (r.1,1+(start+i),false,false) := by
  induction rs generalizing i start with
  | nil=>simp at h
  | cons a rs ih=>
    cases i with
    | zero=>
      simp at h
      subst r
      rfl
    | succ i=>
      have z := ih (start+1) i (by simpa using h)
      have j : 2*(i+1)=2*i+2 := by omega
      rw [j]
      change (emit v (start+1) rs)[2*i]?=_
      simpa only [Nat.add_right_comm start 1 i] using z

theorem odd_index (v start : Nat) (rs : List Lit) (i : Nat) (r : Lit)
    (h : rs[i]?=some r) :
    (emit v start rs)[2*i+1]?=some (v+r.2.1,1+(start+i),true,r.2.2) := by
  induction rs generalizing i start with
  | nil=>simp at h
  | cons a rs ih=>
    cases i with
    | zero=>
      simp at h
      subst r
      rfl
    | succ i=>
      have z := ih (start+1) i (by simpa using h)
      have j : 2*(i+1)+1=(2*i+1)+2 := by omega
      rw [j]
      change (emit v (start+1) rs)[2*i+1]?=_
      simpa only [Nat.add_right_comm start 1 i] using z

/-- For an original signed literal at chronological index e, the
    first two native rows are independent of both certificate choices. -/
theorem original_prefix (n : Nat) (F : Raw) (cert : Certificate) (i : Nat)
    (r : NativeSeatCoordinates.LiteralRecord)
    (found : (NativeSeatCoordinates.oldRecords F)[i]?=some r) :
    let rows := selectedRows n F cert
    let v := n+(NativeSeatCoordinates.oldRecords F).length
    (allRows v rows)[2*i]?=some (n+i,1+i,false,false) ∧
    (allRows v rows)[2*i+1]?=some (v+r.clauseId,1+i,true,r.positive) := by
  have z : (originalRows n (NativeSeatCoordinates.oldRecords F))[i]?=
      some (n+i,r.clauseId,r.positive) := by
    simp [originalRows,List.getElem?_zipIdx,found]
  have idx : i<(originalRows n (NativeSeatCoordinates.oldRecords F)).length := by
    exact List.getElem?_eq_some_iff.mp z |>.1
  have w : (selectedRows n F cert)[i]?=some (n+i,r.clauseId,r.positive) := by
    unfold selectedRows
    rw [List.getElem?_append_left idx]
    exact z
  constructor
  · simpa [allRows,emit] using even_index (n+(NativeSeatCoordinates.oldRecords F).length) 0 _ i _ w
  · simpa [allRows,emit] using odd_index (n+(NativeSeatCoordinates.oldRecords F).length) 0 _ i _ w

theorem isolated_zero (v start : Nat) (rs : List Lit) (port : Port)
    (h : port ∈ emit v start rs) : port.2.1≠0 := by
  obtain ⟨⟨r,i⟩,_,hp⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp hp with h₀|hp
  · subst port; change 1+i≠0; omega
  rcases List.mem_cons.mp hp with h₁|hp
  · subst port; change 1+i≠0; omega
  · cases hp

#print axioms isolated_zero
#print axioms original_prefix

#print axioms even_index
#print axioms odd_index
end Paper7.DiagonalFrontend.NativeOriginalPrefix
