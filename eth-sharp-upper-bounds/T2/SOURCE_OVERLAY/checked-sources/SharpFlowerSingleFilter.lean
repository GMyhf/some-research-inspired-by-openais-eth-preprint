import SharpFlowerAbsorbTick
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure AbsorbQuery where
  n : ℕ
  test : Finset (Fin n)
  j : ℕ
  rows : List (Finset (Fin n))
  positive : 0<rows.length

def AbsorbQuery.ob (q : AbsorbQuery) (i : ℕ) (h:i<q.rows.length) : Absorption :=
  ⟨⟨q.n,q.rows[i],q.test⟩,i,q.j⟩

def AbsorbQuery.found (q : AbsorbQuery) (m : ℕ) : Prop :=
  ∃ (i : ℕ) (h : i<q.rows.length), i<m ∧ (q.ob i h).blocked

noncomputable def AbsorbQuery.hit (q : AbsorbQuery) (m : ℕ) : Bool := by
  classical
  exact decide (q.found m)

def AbsorbQuery.live (q : AbsorbQuery) (i : ℕ) : Word :=
  blockState q.test i q.j (q.rows.drop i) (q.hit i)

def AbsorbQuery.tick (q : AbsorbQuery) (i : ℕ) (h:i<q.rows.length) : AbsorbTick :=
  ⟨q.ob i h,q.rows.drop (i+1),q.hit i⟩

theorem AbsorbQuery.event (q : AbsorbQuery) (i : ℕ) (h:i<q.rows.length) :
    (q.tick i h).input=false::q.live i ∧
    (q.tick i h).out=decide (q.rows.length ≤ i+1)::q.live (i+1) := by
  classical
  have step : q.found (i+1) ↔ q.found i ∨ (q.ob i h).blocked := by
    constructor
    · rintro ⟨j,hj,b,ok⟩
      by_cases same:j=i
      · subst j
        exact Or.inr ok
      · exact Or.inl ⟨j,hj,by omega,ok⟩
    · rintro (⟨j,hj,b,ok⟩ | yes)
      · exact ⟨j,hj,by omega,ok⟩
      · exact ⟨i,h,by omega,yes⟩
  have b : (q.hit i || decide ((q.ob i h).blocked)) = q.hit (i+1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,AbsorbQuery.hit,decide_eq_true_eq]
    exact step.symm
  have flag : (q.rows.drop (i+1)).isEmpty=decide (q.rows.length ≤ i+1) := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
  constructor
  · unfold AbsorbQuery.tick AbsorbTick.input AbsorbQuery.live AbsorbQuery.ob
    rw [List.drop_eq_getElem_cons h]
  · change (q.rows.drop (i+1)).isEmpty::blockState q.test (i+1) q.j (q.rows.drop (i+1))
      (q.hit i || decide ((q.ob i h).blocked))=_
    rw [flag,b]
    rfl

/-- Physically test a single candidate row against every original raw
record with exact ordinal counter and a retained one-bit disjunction. -/
theorem actual_single_filter :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e : ℕ, ∀ q : AbsorbQuery,
      let cap := fun j=>A*((false::q.live j).length+1)^a
      let fix := K*((q.live 0).length+(q.live q.rows.length).length+1)^e
      ∃ t≤fix+spent q.live cap q.rows.length,
        FileCall.Returns Z o (Fields.word (q.live 0)) (Fields.word (q.live q.rows.length)) t
          (max fix (spaceAt q.live cap q.rows.length)) := by
  classical
  obtain ⟨D,d,A,a,go⟩ := actual_absorb_tick.returns
  obtain ⟨Z,o,K,e,loop_⟩ := original D d
  refine ⟨Z,o,A,a,K,e,?_⟩
  intro q
  let n := q.rows.length
  let cap := fun j=>A*((false::q.live j).length+1)^a
  have ready (j : ℕ) (h:j<n) : ∃ t≤cap j,
      FileCall.Returns D d (Fields.word (false::q.live j))
        (Fields.word (decide (n≤j+1)::q.live (j+1))) t (cap j) := by
    obtain ⟨t,ht,ret⟩ := go (q.tick j h)
    rw [(q.event j h).1] at ht ret
    rw [(q.event j h).2] at ret
    exact ⟨t,ht,space_mono ret ht⟩
  let step j := if h:j<n then (ready j h).choose else 0
  have r : Runs D d n q.live step cap (fun j=>decide (n≤j)) := by
    refine ⟨by simp [n,q.positive.ne'],by simp,?_⟩
    intro j h
    exact ⟨by simp [Nat.not_le_of_lt h],by simpa only [step,dif_pos h] using (ready j h).choose_spec.2⟩
  obtain ⟨t,ht,ret⟩ := loop_ n q.live step cap _ r
  refine ⟨t,ht.trans (Nat.add_le_add_left (ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j h=>?_)) _),ret⟩
  simpa only [step,dif_pos h] using (ready j h).choose_spec.1

/-- The set of accepted occurrences is precisely the containment-minimal
set. Equal records have a unique survivor at the earliest source ordinal. -/
theorem retained_minimal {n : ℕ} (rows : List (Finset (Fin n))) (C : Finset (Fin n)) :
    (∃ (j : ℕ) (hj : j<rows.length), rows[j]=C ∧
      ∀ (i : ℕ) (hi : i<rows.length), ¬ (⟨⟨n,rows[i],rows[j]⟩,i,j⟩ : Absorption).blocked) ↔
    C∈rows ∧ ∀ D∈rows, ¬D ⊂ C := by
  classical
  constructor
  · rintro ⟨j,hj,rfl,unblocked⟩
    refine ⟨List.getElem_mem hj,?_⟩
    intro D hD small
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hD
    exact unblocked i hi ((obstruction _).mpr (Or.inl small))
  · rintro ⟨mem,proper⟩
    have exists_ : ∃ j, ∃ hj:j<rows.length, rows[j]=C := by
      obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
      exact ⟨j,hj,e⟩
    let j:=Nat.find exists_
    obtain ⟨hj,eq⟩ := Nat.find_spec exists_
    refine ⟨j,hj,eq,?_⟩
    intro i hi bad
    rcases (obstruction _).mp bad with subset | ⟨same,earlier⟩
    · exact (proper rows[i] (List.getElem_mem hi)) (eq ▸ subset)
    · have eq_ : rows[i]=C := same.trans eq
      exact (Nat.not_le_of_lt earlier) (Nat.find_min' exists_ ⟨hi,eq_⟩)

#print axioms retained_minimal
#print axioms actual_single_filter
end ETHSharpOuter.SparseDfs.Flower



