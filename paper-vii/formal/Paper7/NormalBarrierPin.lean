import Paper7.NormalBarrierFingerprint

/-! Add a positive literal at exactly its existing owner endpoint.  The
same physical edge assignment then belongs to the requested witness
fiber exactly when it had that literal in its old name. -/

namespace Paper7.NormalBarrier.Fingerprint
variable {E S:Type*} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}

def pin (H:Host E S w) (i:Fin w) : Host E S w where
  endpt := H.endpt
  wire := H.wire
  side := H.side
  table s ps := H.table s ps && (if eq:owner H i=s then ps (H.wire i) (H.side i) eq else true)

omit [Fintype E] [Fintype S] in
theorem pin_good (H:Host E S w) (i:Fin w) (y:E→Bool) :
    good (pin H i) y↔good H y ∧ y (H.wire i)=true := by
  constructor
  · intro all
    constructor
    · intro s
      exact (Bool.and_eq_true_iff.mp (all s)).1
    · have h := (Bool.and_eq_true_iff.mp (all (owner H i))).2
      simpa [pin,localBit] using h
  · rintro ⟨ok,bit⟩ s
    apply Bool.and_eq_true_iff.mpr
    exact ⟨ok s,by by_cases eq:owner H i=s <;> simp [localBit,eq,bit]⟩

omit [Fintype S] in
theorem pin_extensions (H:Host E S w) (i:Fin w) (A:Finset (Fin w)) :
    extensions (pin H i) A=if i∈A then extensions H A else ∅ := by
  classical
  ext y
  by_cases hi:i∈A
  · simp only [hi,if_true,extensions,Finset.mem_filter,Finset.mem_univ,true_and,pin_good]
    change (good H y ∧ y (H.wire i)=true) ∧ label H y=A ↔ good H y ∧ label H y=A
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      refine ⟨⟨h.1,?_⟩,h.2⟩
      have h' : i∈label H y := h.2 ▸ hi
      simpa [label] using h'
  · simp only [hi,if_false,extensions,Finset.mem_filter,Finset.mem_univ,true_and,pin_good,Finset.notMem_empty,iff_false]
    rintro ⟨⟨_,bit⟩,h⟩
    change label H y=A at h
    exact hi (h ▸ (show i∈label H y by simp [label,bit]))

omit [Fintype S] in
theorem pin_parity (H:Host E S w) (W:Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) (i:Fin w) :
    (∀A∈W.filter (i∈·),Odd (extensions (pin H i) A).card) ∧
      ∀A∉W.filter (i∈·),(extensions (pin H i) A).card=0 := by
  constructor
  · intro A ha
    obtain ⟨inW,bit⟩ := Finset.mem_filter.mp ha
    simpa [pin_extensions,bit] using odd A inW
  · intro A ha
    by_cases bit:i∈A
    · simpa [pin_extensions,bit] using no A (fun inW => ha (Finset.mem_filter.mpr ⟨inW,bit⟩))
    · simp [pin_extensions,bit]

end Paper7.NormalBarrier.Fingerprint

#print axioms Paper7.NormalBarrier.Fingerprint.pin_parity
