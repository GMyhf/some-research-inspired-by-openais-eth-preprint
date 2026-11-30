import SharpFixedCNF
import Mathlib.Data.List.Nodup

namespace SharpETH.Fixed

variable {n : ℕ}

def scanOne (F : Formula (Fin n)) (v : Fin n) (c : F) : Option (Copies F v) :=
  if h : v ∈ scope c.val then some ⟨⟨c,⟨v,h⟩⟩,rfl⟩ else none

/-- A literal scan of the already parsed order, without Fintype.equivFin. -/
def scanCopies (F : Formula (Fin n)) (v : Fin n) (cs : List F) : List (Copies F v) :=
  cs.filterMap (scanOne F v)

theorem scanOne_some {F : Formula (Fin n)} {v : Fin n} {c : F} {p : Copies F v} :
    scanOne F v c = some p ↔ p.val.1 = c := by
  rcases p with ⟨⟨j,⟨u,hu⟩⟩,he⟩
  change u=v at he
  subst u
  constructor
  · intro h
    unfold scanOne at h
    split at h
    · rename_i hmem
      exact (congrArg (fun q : Copies F v => q.val.1) (Option.some.inj h)).symm
    · cases h
  · intro h
    change j=c at h
    subst j
    simp [scanOne,hu]

theorem scanCopies_mem {F : Formula (Fin n)} {v : Fin n} {cs : List F} (p : Copies F v) :
    p ∈ scanCopies F v cs ↔ p.val.1 ∈ cs := by
  rw [scanCopies,List.mem_filterMap]
  exact ⟨fun ⟨j,h,hp⟩ => (scanOne_some.mp hp).symm ▸ h,
    fun h => ⟨p.val.1,h,scanOne_some.mpr rfl⟩⟩

theorem scanCopies_nodup {F : Formula (Fin n)} {v : Fin n} {cs : List F} (hd : cs.Nodup) :
    (scanCopies F v cs).Nodup := by
  apply List.Nodup.filterMap (l:=cs) _ hd
  intro c c' p hp hp'
  simp only [Option.mem_def, scanOne_some] at hp hp'
  exact hp.symm.trans hp'

theorem scanCopies_card {F : Formula (Fin n)} {v : Fin n} {cs : List F}
    (hd : cs.Nodup) (hc : ∀ c : F, c ∈ cs) :
    (scanCopies F v cs).length = Fintype.card (Copies F v) := by
  classical
  have hs : (scanCopies F v cs).toFinset = Finset.univ := by
    ext p
    simp [scanCopies_mem,hc]
  rw [← List.toFinset_card_of_nodup (scanCopies_nodup hd), hs, Finset.card_univ]

def scanExternal (F : Formula (Fin n)) (v : Fin n) (cs : List F) : List (Wire F) :=
  (scanCopies F v cs).map (fun p => .inl p.val)

theorem scan_external_iff {F : Formula (Fin n)} {v : Fin n} {cs : List F} (w : Wire F)
    (hc : ∀ c : F, c ∈ cs) :
    w ∈ scanExternal F v cs ↔ w ∈ externalList F v := by
  rw [external_list_iff]
  simp only [scanExternal,List.mem_map,scanCopies_mem,hc,true_and]
  exact ⟨fun ⟨p,h⟩ => ⟨p.val,p.property,h.symm⟩,fun ⟨p,hv,hw⟩ => ⟨⟨p,hv⟩,hw.symm⟩⟩

/-- The emitted order may be any complete, non-repeating clause order.
The associated path has the same equality semantics; this says nothing
about the physical cost of scanning raw bits. -/
theorem scan_chain_equiv {F : Formula (Fin n)} {cs : List F}
    (hd : cs.Nodup) (hc : ∀ c : F, c ∈ cs) (v : Fin n) (a : Wire F → Bool) :
    equalScalars a (chainScopes (scanExternal F v cs) (internalList F v)) ↔
      equalScalars a (chainScopes (externalList F v) (internalList F v)) := by
  have hl : (internalList F v).length = (scanExternal F v cs).length - 3 := by
    simp only [internalList,List.length_ofFn,scanExternal,List.length_map]
    rw [scanCopies_card hd hc]
  rw [chain_exact a _ _ hl,chain_exact a _ _ (legalChain F v)]
  simp only [constantOn,scan_external_iff (hc:=hc)]

#print axioms scanOne_some
#print axioms scanCopies_mem
#print axioms scanCopies_nodup
#print axioms scanCopies_card
#print axioms scan_external_iff
#print axioms scan_chain_equiv
end SharpETH.Fixed
