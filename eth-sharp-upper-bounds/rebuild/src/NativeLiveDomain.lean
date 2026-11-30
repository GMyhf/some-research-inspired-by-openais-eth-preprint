import NativePortFilter
import NativeHighNormalized

/-! Keep precisely free slots, in increasing original physical order.
The finite assignment equivalence prevents padding-induced factors. -/
namespace SharpETH.Compact.LiveDomain
open Paper7 NativeDfsControl.Files
open NativePhysicalSlots (slots physical physical_inj occupied ordinal occupied_ordinal)
open NativeHighTerm (mask)

variable {n : Nat}
def free (H : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∉ H)

abbrev Free (H : Finset (Fin n)) := Fin (slots (free H)).length

def embed (H : Finset (Fin n)) : Free H ↪ Fin n :=
  ⟨physical (free H),physical_inj (free H)⟩

def project (H S : Finset (Fin n)) : Finset (Free H) :=
  Finset.univ.filter (fun i => embed H i ∈ S)

theorem embed_free (H : Finset (Fin n)) (i : Free H) : embed H i ∉ H :=
  of_decide_eq_true (occupied (free H) i)

theorem mem_project {H S : Finset (Fin n)} {i : Free H} :
    i∈project H S ↔ embed H i∈S := by simp [project]

theorem mem_image {H : Finset (Fin n)} {s : Finset (Free H)} {i : Free H} :
    embed H i∈s.map (embed H) ↔ i∈s := by simp

theorem map_disjoint (H : Finset (Fin n)) (s : Finset (Free H)) :
    Disjoint (s.map (embed H)) H := by
  apply Finset.disjoint_left.mpr
  rintro i mem bad
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp mem
  exact embed_free H j bad

theorem project_map (H : Finset (Fin n)) (s : Finset (Free H)) :
    project H (s.map (embed H))=s := by
  ext i
  rw [mem_project,mem_image]

theorem map_project (H S : Finset (Fin n)) (good : Disjoint S H) :
    (project H S).map (embed H)=S := by
  ext i
  constructor
  · intro hit
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hit
    exact mem_project.mp hj
  · intro hit
    have h : free H i=true := decide_eq_true (Finset.disjoint_left.mp good hit)
    let j := ordinal (free H) i h
    have v : embed H j=i := occupied_ordinal (free H) i h
    exact Finset.mem_map.mpr ⟨j,mem_project.mpr (v.symm ▸ hit),v⟩

def assignments (H : Finset (Fin n)) :
    Finset (Free H) ≃ {S : Finset (Fin n) // Disjoint S H} where
  toFun s := ⟨s.map (embed H),map_disjoint H s⟩
  invFun S := project H S.val
  left_inv := project_map H
  right_inv S := Subtype.ext (map_project H S.val S.property)

theorem support_subset (H S : Finset (Fin n)) (A : Finset (Free H)) (good : Disjoint S H) :
    project H S⊆A ↔ S⊆A.map (embed H) := by
  constructor
  · intro h
    rw [←map_project H S good]
    exact Finset.map_subset_map.mpr h
  · intro h i hi
    exact mem_image.mp (h (mem_project.mp hi))

theorem count_project (H : Finset (Fin n)) (rows : List (Finset (Fin n)))
    (A : Finset (Free H)) (good : ∀ S∈rows,Disjoint S H) :
    monomialCount (rows.map (project H)) A=monomialCount rows (A.map (embed H)) := by
  induction rows with
  | nil => rfl
  | cons S ts ih =>
    have eq := support_subset H S A (good S List.mem_cons_self)
    have recur := ih (fun R h=>good R (List.mem_cons_of_mem _ h))
    by_cases yes : project H S⊆A
    · have h := eq.mp yes
      simpa [monomialCount,yes,h] using recur
    · have h : ¬S⊆A.map (embed H) := fun e=>yes (eq.mpr e)
      simpa [monomialCount,yes,h] using recur

structure Job where
  n : Nat
  H : Finset (Fin n)
  S : Finset (Fin n)

def Job.input (a : Job) := pair (List.ofFn (free a.H)) (mask a.S)
def Job.out (a : Job) := mask (project a.H a.S)

theorem actual_term : Prints Job.input Job.out := by
  let job := fun a : Job => NativePortFilter.Job.mk a.n (free a.H) (fun i=>decide (i∈a.S))
  apply (NativePortFilter.prints.reindex job).congr
  intro a
  change ((slots (free a.H)).map (fun i=>decide (i∈a.S)))=mask (project a.H a.S)
  apply List.ext_getElem
  · simp [mask]
  · intro j h _
    simp only [List.getElem_map,mask,List.getElem_ofFn]
    have r := show j<(slots (free a.H)).length by simpa only [List.length_map] using h
    change decide (embed a.H ⟨j,r⟩∈a.S) = decide (⟨j,r⟩∈project a.H a.S)
    simp only [mem_project]

#print axioms assignments
#print axioms support_subset
#print axioms count_project
#print axioms actual_term
end SharpETH.Compact.LiveDomain


