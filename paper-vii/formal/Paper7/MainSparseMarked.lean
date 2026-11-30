import Paper7.MainSparseInsertion

/-! The simultaneous marked-degree invariant along the actual branching
rule. The least width controls old clauses; the largest heart controls
new overlapping petals without a disjointness assumption on the petals. -/

namespace Paper7.MainSparse

variable {V:Type} [DecidableEq V]

theorem select_mono {F G:Form V} (sub:F⊆G) (j:ℕ) (S:Cl V) :
    selected F j S⊆selected G j S := Finset.filter_subset_filter _ sub

theorem degree_mono {F G:Form V} (sub:F⊆G) (j:ℕ) (S:Cl V) : degree F j S≤degree G j S :=
  Finset.card_le_card (select_mono sub j S)

theorem degree_union (F G:Form V) (j:ℕ) (S:Cl V) : degree (F∪G) j S≤degree F j S+degree G j S := by
  unfold degree selected
  rw [Finset.filter_union]
  exact Finset.card_union_le ..

theorem width_priority {F:Form V} {M:ℕ} {p:Candidate V} (opt:Optimal F M p)
    (j:ℕ) (earlier:j<p.1) (S:Cl V) (nonempty:S.Nonempty) (proper:S.card<j) :
    degree F j S<M^(j-S.card) := by
  by_contra! many
  have prior := opt.first (j,S) ⟨nonempty,proper,many⟩
  change p.1<j ∨ p.1=j ∧ S.card≤p.2.card at prior
  omega

theorem heart_priority {F:Form V} {M:ℕ} {p:Candidate V} (opt:Optimal F M p)
    (S:Cl V) (larger:p.2.card<S.card) (proper:S.card<p.1) :
    degree F p.1 S<M^(p.1-S.card) := by
  by_contra! many
  have sp : 0<S.card := Nat.zero_lt_of_lt larger
  have prior := opt.first (p.1,S) ⟨Finset.card_pos.mp sp,proper,many⟩
  change p.1<p.1 ∨ p.1=p.1 ∧ S.card≤p.2.card at prior
  omega

theorem petal_degree {F:Form V} {M:ℕ} (m:0<M) {p:Candidate V} (opt:Optimal F M p)
    (j:ℕ) (S:Cl V) (pos:S.Nonempty) (proper:S.card<j) :
    degree (petals F p.1 p.2) j S<M^(j-S.card) := by
  let all := selected (petals F p.1 p.2) j S
  by_cases any:all.Nonempty
  · obtain ⟨P,hP⟩ := any
    obtain ⟨petal,hj,sub⟩ := Finset.mem_filter.mp hP
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp petal
    have disj : Disjoint p.2 S := Finset.disjoint_left.mpr (fun l lh ls => (Finset.mem_sdiff.mp (sub ls)).2 lh)
    have jsize := petal_size hC
    have card := Finset.card_union_of_disjoint disj
    have plus : (p.2∪S).card=p.2.card+S.card := card
    have sc := Finset.card_pos.mpr pos
    have hc := opt.valid.2.1
    have heavy := heart_priority opt (p.2∪S) (by omega) (by omega)
    have cover : all ⊆ (selected F p.1 (p.2∪S)).image (fun Y => Y\p.2) := by
      intro P hit
      obtain ⟨pe,_,ss⟩ := Finset.mem_filter.mp hit
      obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp pe
      obtain ⟨old,sz,hh⟩ := Finset.mem_filter.mp hY
      exact Finset.mem_image.mpr ⟨Y,Finset.mem_filter.mpr ⟨old,sz,Finset.union_subset hh (ss.trans Finset.sdiff_subset)⟩,rfl⟩
    have actual := (Finset.card_le_card cover).trans Finset.card_image_le
    change all.card<_
    apply actual.trans_lt
    change degree F p.1 (p.2∪S)<_
    rwa [show j-S.card=p.1-(p.2∪S).card by omega]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp any
    change all.card<_
    rw [empty,Finset.card_empty]
    exact pow_pos m _

theorem inserted_degree {F:Form V} {M:ℕ} (m:2≤M) {p:Candidate V} (opt:Optimal F M p)
    (side:Bool) (j:ℕ) (S:Cl V) (pos:S.Nonempty) (proper:S.card<j) :
    degree (inserted F p side) j S<M^(j-S.card) := by
  have one : 1<M^(j-S.card) := Nat.one_lt_pow (by omega) (by omega)
  cases side with
  | false =>
    have sub : selected (inserted F p false) j S⊆{p.2} := fun C hc => by
      simpa [additions] using inserted_mem_additions p false (Finset.mem_filter.mp hc).1
    exact (by simpa using Finset.card_le_card sub : degree (inserted F p false) j S≤1).trans_lt one
  | true =>
    have sc := Finset.card_pos.mpr pos
    have sub : selected (inserted F p true) j S⊆selected (petals F p.1 p.2) j S := by
      intro C hC
      obtain ⟨ins,width,core⟩ := Finset.mem_filter.mp hC
      have all := inserted_mem_additions p true ins
      rcases Finset.mem_union.mp all with pe|unit
      · exact Finset.mem_filter.mpr ⟨pe,width,core⟩
      · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp unit
        simp only [Finset.card_singleton] at width
        omega
    exact (Finset.card_le_card sub).trans_lt (petal_degree (by omega) opt j S pos proper)

def marksAfter (F B:Form V) (p:Candidate V) (s:Bool) : Form V :=
  (B∩child F p s) ∪ inserted F p s

def boundedMarks (B:Form V) (M k:ℕ) : Prop :=
  ∀j, j<k→∀S:Cl V,S.Nonempty→S.card<j→degree B j S<2*M^(j-S.card)

theorem marks_subset (F B:Form V) (p:Candidate V) (s:Bool) : marksAfter F B p s⊆child F p s :=
  Finset.union_subset Finset.inter_subset_right Finset.sdiff_subset

theorem marks_step {F B:Form V} (sub:B⊆F) {M k:ℕ} (m:2≤M) {p:Candidate V} (opt:Optimal F M p)
    (s:Bool) (old:boundedMarks B M k) : boundedMarks (marksAfter F B p s) M k := by
  intro j jk S pos proper
  by_cases young:j<p.1
  · have older := (degree_mono (F := B∩child F p s) (Finset.inter_subset_left.trans sub) j S).trans_lt (width_priority opt j young S pos proper)
    have new := inserted_degree m opt s j S pos proper
    have total := degree_union (B∩child F p s) (inserted F p s) j S
    change degree (B∩child F p s ∪ inserted F p s) j S<_
    omega
  · have mono : selected (marksAfter F B p s) j S ⊆ selected B j S := by
      intro C hC
      obtain ⟨mark,w,core⟩ := Finset.mem_filter.mp hC
      rcases Finset.mem_union.mp mark with kept|fresh
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp kept).1,w,core⟩
      · have had := (insertion_width opt.valid s fresh).2
        omega
    exact (Finset.card_le_card mono).trans_lt (old j jk S pos proper)

end Paper7.MainSparse

#print axioms Paper7.MainSparse.petal_degree
#print axioms Paper7.MainSparse.marks_step
