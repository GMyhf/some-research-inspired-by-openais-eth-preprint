import Paper7.NormalBarrierOwnedLocals

/-! Positive pins are imposed inside the same actual owner's local
sum, including a witness bit private to that vertex. No physical
incidence or port is created. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedLocals
open scoped Classical
variable {E S : Type*} [Fintype E] [Fintype S] [DecidableEq S] {w : ℕ}

def pin (H : Model E S w) (i : Fin w) : Model E S w where
  endpt:=H.endpt
  hidden:=H.hidden
  owner:=H.owner
  bit:=H.bit
  table s ps bs:=H.table s ps bs && (if H.owner i=s then H.bit s i ps bs else true)

omit [Fintype E] [Fintype S] in
theorem pin_good (H : Model E S w) (i : Fin w) (x : World H) :
    good (pin H i) x ↔ good H x ∧ i∈label H x := by
  constructor
  · intro all_
    refine ⟨fun s=>(Bool.and_eq_true_iff.mp (all_ s)).1,?_⟩
    have h:=(Bool.and_eq_true_iff.mp (all_ (H.owner i))).2
    simpa [pin,label] using h
  · rintro ⟨ok,bit⟩ s
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok s,?_⟩
    change (if H.owner i=s then H.bit s i _ _ else true)=true
    by_cases eq:H.owner i=s
    · subst s;simpa [label] using bit
    · rw [if_neg eq]

theorem pin_extensions (H : Model E S w) (i : Fin w) (A : Finset (Fin w)) :
    extensions (pin H i) A=if i∈A then extensions H A else ∅ := by
  ext x
  by_cases bit:i∈A
  · simp only [bit,if_true,extensions,Finset.mem_filter,Finset.mem_univ,true_and,pin_good]
    change (good H x ∧ i∈label H x) ∧ label H x=A ↔ good H x ∧ label H x=A
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · exact fun h=>⟨⟨h.1,h.2 ▸ bit⟩,h.2⟩
  · simp only [bit,if_false,extensions,Finset.mem_filter,Finset.mem_univ,true_and,pin_good,Finset.notMem_empty,iff_false]
    rintro ⟨⟨_,hi⟩,h⟩
    change label H x=A at h
    exact bit (h ▸ hi)

theorem pin_parity (H : Model E S w) (W : Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) (i:Fin w) :
    (∀A∈W.filter (i∈·),Odd (extensions (pin H i) A).card) ∧
      ∀A∉W.filter (i∈·),(extensions (pin H i) A).card=0 := by
  constructor
  · intro A ha
    obtain ⟨inW,bit⟩:=Finset.mem_filter.mp ha
    simpa [pin_extensions,bit] using odd A inW
  · intro A ha
    by_cases bit:i∈A
    · simpa [pin_extensions,bit] using no A (fun inW=>ha (Finset.mem_filter.mpr ⟨inW,bit⟩))
    · simp [pin_extensions,bit]

omit [Fintype E] [Fintype S] in
theorem same_graph (H : Model E S w) (i : Fin w) :
    (pin H i).endpt=H.endpt ∧ (pin H i).hidden=H.hidden ∧ (pin H i).owner=H.owner :=
  ⟨rfl,rfl,rfl⟩

end Paper7.NormalBarrier.OwnedLocals
#print axioms Paper7.NormalBarrier.OwnedLocals.pin_parity
#print axioms Paper7.NormalBarrier.OwnedLocals.same_graph
