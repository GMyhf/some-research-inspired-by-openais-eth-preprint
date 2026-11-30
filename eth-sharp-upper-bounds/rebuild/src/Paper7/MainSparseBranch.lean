import Paper7.DefinitionalCNF
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-! The disjoint branching operation in MAIN's width-k sparsification. A
finite antichain of literal sets retains the full declared variable domain.
Children partition all models and therefore preserve arbitrary weights. -/

namespace Paper7.MainSparse
open scoped BigOperators

variable {V:Type} [DecidableEq V]
abbrev Lit (V:Type) := V×Bool
abbrev Cl (V:Type) := Finset (Lit V)
abbrev Form (V:Type) := Finset (Cl V)

def sat (x:V→Bool) (C:Cl V) : Prop := ∃l∈C,x l.1=l.2
def models (F:Form V) (x:V→Bool) : Prop := ∀C∈F,sat x C

def flip (l:Lit V) : Lit V := (l.1,!l.2)

def taut (C:Cl V) : Prop := ∃l∈C,flip l∈C
instance (C:Cl V) : Decidable (taut C) := by unfold taut; infer_instance

def keep (F:Form V) := F.filter (fun C => ¬taut C)
def minimal (F:Form V) := F.filter (fun C => ∀D∈F,D⊆C→C⊆D)
def normalize (F:Form V) := minimal (keep F)

def antichain (F:Form V) : Prop := ∀C∈F,∀D∈F,C⊆D→C=D

omit [DecidableEq V] in
theorem sat_mono {x:V→Bool} {C D:Cl V} (sub:C⊆D) : sat x C→sat x D :=
  fun ⟨l,hit,eq⟩ => ⟨l,sub hit,eq⟩

omit [DecidableEq V] in
theorem taut_sat {C:Cl V} (yes:taut C) (x:V→Bool) : sat x C := by
  obtain ⟨⟨v,b⟩,hit,opp⟩ := yes
  by_cases eq:x v=b
  · exact ⟨_,hit,eq⟩
  · refine ⟨_,opp,?_⟩
    change x v = !b
    cases b <;> cases h:x v <;> simp_all

theorem kept_models (F:Form V) (x:V→Bool) : models (keep F) x ↔ models F x := by
  constructor
  · intro h C hit
    by_cases tr:taut C
    · exact taut_sat tr x
    · exact h C (Finset.mem_filter.mpr ⟨hit,tr⟩)
  · exact fun h C hit => h C (Finset.mem_filter.mp hit).1

theorem minimal_below (F:Form V) (C:Cl V) (hc:C∈F) : ∃D∈minimal F,D⊆C := by
  let below := F.filter (fun D => D⊆C)
  have hw : C∈below := Finset.mem_filter.mpr ⟨hc,Finset.Subset.rfl⟩
  obtain ⟨D,hD,sm⟩ := below.exists_min_image Finset.card ⟨C,hw⟩
  have hd := Finset.mem_filter.mp hD
  refine ⟨D,Finset.mem_filter.mpr ⟨hd.1,fun E he le => ?_⟩,hd.2⟩
  have least := sm E (Finset.mem_filter.mpr ⟨he,le.trans hd.2⟩)
  exact (Finset.eq_of_subset_of_card_le le least).ge

theorem minimal_models (F:Form V) (x:V→Bool) : models (minimal F) x ↔models F x := by
  constructor
  · intro h C hc
    obtain ⟨D,hd,sub⟩ := minimal_below F C hc
    exact sat_mono sub (h D hd)
  · exact fun h C hc => h C (Finset.mem_filter.mp hc).1

theorem normalize_models (F:Form V) (x:V→Bool) : models (normalize F) x ↔models F x :=
  (minimal_models _ _).trans (kept_models _ _)

theorem minimal_antichain (F:Form V) : antichain (minimal F) := by
  intro C hC D hD sub
  exact Finset.Subset.antisymm sub ((Finset.mem_filter.mp hD).2 C (Finset.mem_filter.mp hC).1 sub)

def selected (F:Form V) (c:ℕ) (H:Cl V) := F.filter (fun C => C.card=c ∧ H⊆C)
def remaining (F:Form V) (c:ℕ) (H:Cl V) := F\selected F c H
def petals (F:Form V) (c:ℕ) (H:Cl V) := (selected F c H).image (fun C => C\H)
def units (H:Cl V) : Form V := H.image (fun l => {flip l})
def left (F:Form V) (c:ℕ) (H:Cl V) := minimal (insert H (remaining F c H))
def right (F:Form V) (c:ℕ) (H:Cl V) := minimal (remaining F c H ∪ petals F c H ∪ units H)

theorem units_iff (H:Cl V) (x:V→Bool) : models (units H) x ↔ ¬sat x H := by
  have flips (l:Lit V) : x (flip l).1=(flip l).2 ↔ x l.1≠l.2 := by
    rcases l with ⟨v,b⟩
    cases b <;> cases h:x v <;> simp [flip,h]
  simp only [models,units,Finset.forall_mem_image,sat,Finset.mem_singleton,
    exists_eq_left,flips,not_exists,not_and]

theorem left_models (F:Form V) (c:ℕ) (H:Cl V) (x:V→Bool) :
    models (left F c H) x ↔ models F x ∧ sat x H := by
  rw [left,minimal_models]
  constructor
  · intro h
    have own := h H (Finset.mem_insert_self ..)
    refine ⟨fun C hc => ?_,own⟩
    by_cases sel:C∈selected F c H
    · exact sat_mono (Finset.mem_filter.mp sel).2.2 own
    · exact h C (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hc,sel⟩))
  · rintro ⟨all,own⟩ C hC
    rcases Finset.mem_insert.mp hC with rfl|other
    · exact own
    · exact all C (Finset.mem_sdiff.mp other).1

theorem right_models (F:Form V) (c:ℕ) (H:Cl V) (x:V→Bool) :
    models (right F c H) x ↔ models F x ∧ ¬sat x H := by
  rw [right,minimal_models]
  constructor
  · intro h
    have no := (units_iff H x).mp (fun C hc => h C (Finset.mem_union_right _ hc))
    refine ⟨fun C hc => ?_,no⟩
    by_cases sel:C∈selected F c H
    · have pe : C\H∈petals F c H := Finset.mem_image.mpr ⟨C,sel,rfl⟩
      exact sat_mono Finset.sdiff_subset (h _ (Finset.mem_union_left _ (Finset.mem_union_right _ pe)))
    · exact h C (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc,sel⟩)))
  · rintro ⟨all,no⟩ C hC
    rcases Finset.mem_union.mp hC with earlier|unit
    · rcases Finset.mem_union.mp earlier with untouched|petal
      · exact all C (Finset.mem_sdiff.mp untouched).1
      · obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp petal
        obtain ⟨l,hl,eq⟩ := all D (Finset.mem_filter.mp hd).1
        exact ⟨l,Finset.mem_sdiff.mpr ⟨hl,fun hit => no ⟨l,hit,eq⟩⟩,eq⟩
    · exact (units_iff H x).mpr no C unit

noncomputable def weight [Fintype V] {R:Type} [AddCommMonoid R] (F:Form V) (w:(V→Bool)→R) : R := by
  classical
  exact ∑x,if models F x then w x else 0

theorem weighted_partition [Fintype V] {R:Type} [AddCommMonoid R] (F:Form V) (c:ℕ) (H:Cl V) (w:(V→Bool)→R) :
    weight F w=weight (left F c H) w+weight (right F c H) w := by
  classical
  unfold weight
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [left_models,right_models]
  by_cases yes:models F x <;> by_cases hit:sat x H <;> simp [yes,hit]

def fromList (F:DefinitionalCNF.CNF V) : Form V := (F.map List.toFinset).toFinset

theorem model_bridge (F:DefinitionalCNF.CNF V) (x:V→Bool) :
    models (normalize (fromList F)) x ↔ DefinitionalCNF.Holds F x := by
  have val (l:Lit V) : DefinitionalCNF.literalValue x l=true ↔ x l.1=l.2 := by
    rcases l with ⟨v,b⟩
    cases b <;> cases h:x v <;> simp [DefinitionalCNF.literalValue,h]
  rw [normalize_models]
  simp [models,fromList,sat,DefinitionalCNF.Holds,DefinitionalCNF.clauseValue,List.any_eq_true,val]

end Paper7.MainSparse

#print axioms Paper7.MainSparse.model_bridge
#print axioms Paper7.MainSparse.weighted_partition
