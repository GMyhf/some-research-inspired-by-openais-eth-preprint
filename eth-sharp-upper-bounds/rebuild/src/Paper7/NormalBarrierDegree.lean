import Paper7.NormalBarrierSparse

/-! The original-witness Reed--Muller information set and minimum
weight. The witness for each assignment off a maximal monomial is
constructed using the actual square-free coefficient restriction. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite

variable {V R:Type*} [DecidableEq V] [AddCommGroup R]

def anf (c:Finset V→R) (x:Finset V) := ∑A∈x.powerset,c A

def degreeAtMost (d:ℕ) (c:Finset V→R) := ∀A,d<A.card→c A=0

theorem anf_faithful (c:Finset V→R) (X:Finset V) (zero:∀A⊆X,anf c A=0) : c X=0 := by
  induction X using Finset.strongInduction with
  | H s ih =>
    have a := zero s Finset.Subset.rfl
    rw [anf,←Finset.sum_erase_add _ _ (Finset.mem_powerset_self s)] at a
    have b : (∑U∈s.powerset.erase s,c U)=0 := by
      apply Finset.sum_eq_zero
      intro U h
      have proper := Finset.mem_ssubsets.mp (show U∈s.ssubsets from h)
      exact ih U proper (fun A small => zero A (small.trans proper.1))
    simpa [b] using a

theorem degree_ball (d:ℕ) (c:Finset V→R) (degree:degreeAtMost d c) :
    (∃X,anf c X≠0) ↔ ∃X,X.card≤d ∧ anf c X≠0 := by
  refine ⟨?_,fun ⟨x,_,hx⟩ => ⟨x,hx⟩⟩
  rintro ⟨X,w⟩
  by_contra! zero
  apply w
  apply Finset.sum_eq_zero
  intro A _
  by_cases small:A.card≤d
  · exact anf_faithful c A (fun U sub => zero U ((Finset.card_le_card sub).trans small))
  · exact degree A (by omega)

variable [Fintype V]

def supportOf (c:Finset V→R) [DecidablePred (fun A => c A≠0)] : Finset (Finset V) :=
  Finset.univ.filter (fun A => c A≠0)

def restrictCoeff (c:Finset V→R) (A U S:Finset V) : R :=
  ∑T∈(A∪U).powerset,if T∩A=S then c T else 0

omit [Fintype V] in
theorem restricted_anf (c:Finset V→R) (A U C:Finset V) (h:C⊆A) :
    anf (restrictCoeff c A U) C=anf c (C∪(U\A)) := by
  classical
  rw [anf]
  unfold restrictCoeff
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_powerset]
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simp only [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · intro ⟨sub,inter⟩ i hi
    by_cases ia:i∈A
    · exact Finset.mem_union_left _ (inter (Finset.mem_inter.mpr ⟨hi,ia⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨((Finset.mem_union.mp (sub hi)).resolve_left ia),ia⟩)
  · intro all
    refine ⟨?_,?_⟩
    · intro i hi
      rcases Finset.mem_union.mp (all hi) with hc|hu
      · exact Finset.mem_union_left _ (h hc)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hu).1
    · intro i hi
      have pair := Finset.mem_inter.mp hi
      exact (Finset.mem_union.mp (all pair.1)).resolve_right (fun bad => (Finset.mem_sdiff.mp bad).2 pair.2)

omit [Fintype V] in
theorem maximal_preserved (c:Finset V→R) (A U:Finset V) (maximal:∀T,A⊆T→c T≠0→T=A) :
    restrictCoeff c A U A=c A := by
  unfold restrictCoeff
  rw [Finset.sum_eq_single A]
  · simp
  · intro T _ neq
    by_cases h:T∩A=A
    · have sub : A⊆T := fun i hi => (Finset.mem_inter.mp (h ▸ hi)).1
      have z : c T=0 := by by_contra nz; exact neq (maximal T sub nz)
      simp [z]
    · simp [h]
  · simp

omit [Fintype V] in
/-- Every outside assignment has a full accepted extension. -/
theorem maximal_extension (c:Finset V→R) (A U:Finset V) (nz:c A≠0) (maximal:∀T,A⊆T→c T≠0→T=A) :
    ∃C⊆A,anf c (C∪(U\A))≠0 := by
  by_contra! no
  have z := anf_faithful (restrictCoeff c A U) A (fun C hc => (restricted_anf c A U C hc).trans (no C hc))
  exact nz ((maximal_preserved c A U maximal).symm.trans z)

noncomputable def witnesses (c:Finset V→R) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun X => anf c X≠0)

theorem min_weight (d:ℕ) (c:Finset V→R) (degree:degreeAtMost d c) (nonempty:∃x,anf c x≠0) :
    2^(Fintype.card V-d)≤(witnesses c).card := by
  classical
  let S := supportOf c
  have some : S.Nonempty := by
    obtain ⟨X,x⟩ := nonempty
    obtain ⟨A,_,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero x
    exact ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  obtain ⟨A,ah,top⟩ := Finset.exists_max_image S Finset.card some
  have nz := (Finset.mem_filter.mp ah).2
  have size : A.card≤d := by by_contra! big; exact nz (degree A big)
  have maxl (T) (sub:A⊆T) (alive:c T≠0) : T=A :=
    (Finset.eq_of_subset_of_card_le sub (top T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,alive⟩))).symm
  let select (U:Finset V) := (maximal_extension c A U nz maxl).choose
  let extend (U:Finset V) := select U∪(U\A)
  have extOK (U) : select U⊆A ∧ anf c (extend U)≠0 := (maximal_extension c A U nz maxl).choose_spec
  have drop (U:Finset V) (sub:U⊆Aᶜ) : (extend U)\A=U := by
    ext i
    have a := (extOK U).1
    have b : i∈U→i∉A := fun hi => Finset.mem_compl.mp (sub hi)
    simp only [extend,Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨p,q⟩; exact p.elim (fun xs => (q (a xs)).elim) And.left
    · exact fun hi => ⟨Or.inr ⟨hi,b hi⟩,b hi⟩
  have card := Finset.card_le_card_of_injOn extend (s := Aᶜ.powerset) (t := witnesses c) (fun U _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(extOK U).2⟩) (fun U hu W hw eq =>
    (drop U (Finset.mem_powerset.mp hu)).symm.trans ((congrArg (·\A) eq).trans (drop W (Finset.mem_powerset.mp hw))))
  rw [Finset.card_powerset,Finset.card_compl] at card
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left size _)).trans card

theorem projected_support (d:ℕ) {Y:Type*} (rel:Y→Finset V→R) (degree:∀y,degreeAtMost d (rel y))
    (P:Finset (Finset V)) (projection:∀y x,anf (rel y) x≠0→x∈P) (sat:∃y x,anf (rel y) x≠0) :
    2^(Fintype.card V-d)≤P.card := by
  classical
  obtain ⟨y,x,nz⟩ := sat
  exact (min_weight d (rel y) (degree y) ⟨x,nz⟩).trans (Finset.card_le_card
    (fun z hz => projection y z (Finset.mem_filter.mp hz).2))

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.degree_ball
#print axioms Paper7.NormalBarrier.min_weight
#print axioms Paper7.NormalBarrier.projected_support
