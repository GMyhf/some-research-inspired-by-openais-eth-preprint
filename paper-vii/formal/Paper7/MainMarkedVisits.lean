import Paper7.MainMarkedReuse

/-! Index only second-pass rows that are really selected. Count them against
the original two-scan visits at each tuple, correction and Hermite node. -/
namespace Paper7.MainMarkedReuse
open MainScan MainMeasurements MainGroups MainVisits MainReconstruction
open scoped BigOperators Polynomial Classical

variable {G : Type} [Fintype G] [DecidableEq G] {W M : G→Type}
variable [∀ g,Fintype (W g)] [∀ g,DecidableEq (W g)] [∀ g,DecidableEq (M g)]

noncomputable def eligible (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allow : ∀g,Finset (W g))
    (y : Words M) (g : G) : Finset (W g) :=
  if ∀g,(first order mu y g).1.isSome then selected mu allow y g else ∅

abbrev Visit (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g) (allow : ∀g,Finset (W g)) (y : Words M) :=
  Σ g, ↥(eligible order mu allow y g)

theorem eligible_count {R : Type} [CommSemiring R] (order : ∀g, Enumeration (W g)) (mu : ∀g, W g→M g)
    (allow : ∀g,Finset (W g)) (y : Words M) (f : G→Words W→R) :
    Fintype.card (Visit order mu allow y)≤(tupleScan order mu allow f y).2 := by
  classical
  rw [Fintype.card_sigma]
  by_cases ok : ∀g,(first order mu y g).1.isSome
  · simp only [eligible,if_pos ok,Fintype.card_coe,tupleScan,dif_pos ok,second,accumulate_cost,rows_length]
    exact (Finset.sum_le_sum (fun g _ => Finset.card_le_univ (selected mu allow y g))).trans
      (Nat.le_add_left _ _)
  · simp [eligible,ok,tupleScan]

variable {V F T R : Type} [Fintype V] [DecidableEq V] [Fintype F] [Fintype T] [CommRing R] [Algebra ℚ R]
variable {I : F→Type}

abbrev touches (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) :=
  (Finset.univ : Finset (Finset V)).filter (fun e => e.card≤q)

abbrev All (L : T→Layout V F) (q : ℕ) :=
  Σ t : T, Σ E : ↥(touches V q), Σ _D : ↥E.val.powerset, Σ y,
    Visit (L t).order (measure (L t).C (L t).D (L t).norm) (fixed (L t) E.val) y

theorem original_count (L : T→Layout V F) (q : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (points : T→ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) :
    Fintype.card (All L q)≤∑t,nodeVisits (L t) q row (points t) φ weight := by
  classical
  simp only [All,Fintype.card_sigma,nodeVisits]
  apply Finset.sum_le_sum
  intro t _
  conv_rhs => rw [←Finset.sum_coe_sort]
  apply Finset.sum_le_sum
  intro E _
  conv_rhs => rw [←Finset.sum_coe_sort]
  apply Finset.sum_le_sum
  intro D _
  apply Finset.sum_le_sum
  intro y _
  simpa only [Visit,Fintype.card_sigma] using eligible_count (L t).order (measure (L t).C (L t).D (L t).norm)
    (fixed (L t) E.val) y (jetGroup (L t) (q+1) row (points t) φ weight (E.val \ D.val))

def owned (L : Layout V F) (M : Finset V) (g : Fin L.ng) :=
  Finset.univ.filter (fun i : Fin (L.size g) => L.coords ⟨g,i⟩∈M)

omit [Fintype V] [Fintype F] in
theorem owned_count (L : Layout V F) (M : Finset V) (g : Fin L.ng) :
    (owned L M g).card≤M.card := by
  apply Finset.card_le_card_of_injOn (fun i => L.coords ⟨g,i⟩)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ h
    exact (Sigma.mk.inj_iff.mp (L.coords.injective h)).2 |> eq_of_heq

variable (L : T→Layout V F) (q : ℕ) (M₀ : Finset V)

abbrev Local (v : All L q) := ↥(owned (L v.1) M₀ v.2.2.2.2.1)

noncomputable def wire {H : Type} (pin : V→Bool→TreeDescent.Wire ℚ H) (v : All L q)
    (i : Local L q M₀ v) : TreeDescent.Wire ℚ H :=
  pin ((L v.1).coords ⟨v.2.2.2.2.1,i.1⟩) (decide (i.1∈v.2.2.2.2.2.val))

theorem original_overhead {H Y : Type} (a : ℕ) (cap rows D s : ℕ) (groups : ∀k,(L k).ng≤cap)
    (rowCount : ∀k,(∑g,(L k).count g)≤rows) (height : ∀k,(L k).D≤D) (sizes : ∀k g,(L k).size g≤s)
    (row : (Σ f,I f)→V→ℚ[X]) (points : T→ℚ) (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R)
    (pin : V→Bool→TreeDescent.Wire ℚ H) (get : TreeDescent.Circuit ℚ H (All L q×Fin (a*(q+1))))
    (finish : TreeDescent.Circuit ℚ (All L q×Fin (a*(q+1))) Y) :
    (marked (a*(q+1)) get (wire L q M₀ pin) finish).gates ≤ get.gates+finish.gates+
      (2*Fintype.card T*cap*corrections (Fintype.card V) q*(2*D+1)^rows*2^s)*(M₀.card+a*(q+1)) := by
  apply marked_bound
  · intro v
    simpa only [Local,Fintype.card_coe] using owned_count (L v.1) M₀ v.2.2.2.2.1
  · exact (original_count L q row points φ weight).trans (total_visits L points q cap rows D s groups rowCount height sizes row φ weight)

end Paper7.MainMarkedReuse
#print axioms Paper7.MainMarkedReuse.original_count
#print axioms Paper7.MainMarkedReuse.original_overhead
