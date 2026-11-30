import Paper7.CNFCloningWeights
import Mathlib.Data.Finset.Prod

/-! A concrete CNF for exactly one selected member of a declared finite
list of different edges. Ordered distinct pairs are used for a simple
uniform bound; no witness variables occur in this local constraint. -/

namespace Paper7.ExactOneCNF

open DefinitionalCNF

variable {E : Type} [DecidableEq E]

def pairs (s : Finset E) : Finset (E×E) := (s×ˢs).filter (fun p => p.1≠p.2)

noncomputable def formula (s : Finset E) : CNF E :=
  [s.toList.map (fun e => (e,true))] ++
    (pairs s).toList.map (fun p => [(p.1,false),(p.2,false)])

theorem holds_iff (s : Finset E) (z : E → Bool) :
    Holds (formula s) z ↔ ∃! e, e∈s ∧ z e=true := by
  have hfirst : Holds [s.toList.map (fun e => (e,true))] z ↔
      ∃ e∈s, z e=true := by
    simp [Holds,clauseValue,literalValue,List.any_eq_true]
  have hpair : Holds ((pairs s).toList.map
      (fun p => [(p.1,false),(p.2,false)])) z ↔
      ∀ a∈s, ∀ b∈s, a≠b → z a=true → z b≠true := by
    constructor
    · intro h a ha b hb hab hz
      have hh := h [(a,false),(b,false)] (List.mem_map.mpr
        ⟨(a,b),by simp [pairs,ha,hb,hab],rfl⟩)
      simpa [clauseValue,literalValue,hz] using hh
    · intro h c hc
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp hc
      have hp' : (a∈s ∧ b∈s) ∧ a≠b := by simpa [pairs] using hp
      by_cases ha : z a=true
      · have hb := h a hp'.1.1 b hp'.1.2 hp'.2 ha
        simp [clauseValue,literalValue,ha,hb]
      · simp [clauseValue,literalValue,ha]
  rw [formula,holds_append,hfirst,hpair]
  constructor
  · rintro ⟨⟨e,he,hz⟩,hp⟩
    refine ⟨e,⟨he,hz⟩,?_⟩
    intro a ha
    by_contra hne
    exact hp a ha.1 e he hne ha.2 hz
  · rintro ⟨e,he,hu⟩
    refine ⟨⟨e,he⟩,?_⟩
    intro a ha b hb hab hza hzb
    exact hab ((hu a ⟨ha,hza⟩).trans (hu b ⟨hb,hzb⟩).symm)

theorem pair_count (s : Finset E) : (pairs s).card≤s.card^2 := by
  exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_product,pow_two])

theorem clause_count (s : Finset E) : (formula s).length≤1+s.card^2 := by
  simp only [formula,List.length_append,List.length_singleton,List.length_map,
    Finset.length_toList]
  exact Nat.add_le_add_left (pair_count s) 1

theorem clause_width (s : Finset E) :
    ∀ c∈formula s, c.length≤max s.card 2 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have he : c=s.toList.map (fun e => (e,true)) := List.mem_singleton.mp hc
    rw [he,List.length_map,Finset.length_toList]
    exact le_max_left _ _
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
    exact le_max_right _ _

theorem positions (s : Finset E) :
    ((formula s).map List.length).sum≤s.card+2*s.card^2 := by
  have he : ((formula s).map List.length).sum=s.card+2*(pairs s).card := by
    simp [formula,List.map_map,Function.comp_def]
    omega
  rw [he]
  have hh := pair_count s
  omega

/-- Executable variant for an explicitly supplied incident-edge list. -/
def listFormula (s : List E) : CNF E :=
  [s.map (fun e => (e,true))] ++
    ((s.product s).filter (fun p => p.1≠p.2)).map
      (fun p => [(p.1,false),(p.2,false)])

theorem list_holds_iff (s : List E) (z : E → Bool) :
    Holds (listFormula s) z ↔ ∃! e, e∈s ∧ z e=true := by
  have hfirst : Holds [s.map (fun e => (e,true))] z ↔
      ∃ e∈s, z e=true := by
    simp [Holds,clauseValue,literalValue,List.any_eq_true]
  have hpair : Holds (((s.product s).filter (fun p => p.1≠p.2)).map
      (fun p => [(p.1,false),(p.2,false)])) z ↔
      ∀ a∈s, ∀ b∈s, a≠b → z a=true → z b≠true := by
    constructor
    · intro h a ha b hb hab hz
      have hh := h [(a,false),(b,false)] (List.mem_map.mpr
        ⟨(a,b),by simp [ha,hb,hab],rfl⟩)
      simpa [clauseValue,literalValue,hz] using hh
    · intro h c hc
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp hc
      have hp' : (a∈s ∧ b∈s) ∧ a≠b := by simpa using hp
      by_cases ha : z a=true
      · have hb := h a hp'.1.1 b hp'.1.2 hp'.2 ha
        simp [clauseValue,literalValue,ha,hb]
      · simp [clauseValue,literalValue,ha]
  rw [listFormula,holds_append,hfirst,hpair]
  constructor
  · rintro ⟨⟨e,he,hz⟩,hp⟩
    refine ⟨e,⟨he,hz⟩,?_⟩
    intro a ha
    by_contra hne
    exact hp a ha.1 e he hne ha.2 hz
  · rintro ⟨e,he,hu⟩
    refine ⟨⟨e,he⟩,?_⟩
    intro a ha b hb hab hza hzb
    exact hab ((hu a ⟨ha,hza⟩).trans (hu b ⟨hb,hzb⟩).symm)

theorem list_count (s : List E) : (listFormula s).length≤1+s.length^2 := by
  have h := List.length_filter_le (fun p : E×E => p.1≠p.2) (s.product s)
  have hl : (s.product s).length=s.length*s.length := List.length_product s s
  rw [hl] at h
  simpa only [listFormula,List.length_append,List.length_singleton,List.length_map,
    pow_two] using Nat.add_le_add_left h 1

theorem list_width (s : List E) :
    ∀ c∈listFormula s, c.length≤max s.length 2 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have he : c=s.map (fun e => (e,true)) := List.mem_singleton.mp hc
    rw [he,List.length_map]
    exact le_max_left _ _
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
    exact le_max_right _ _

#print axioms holds_iff
#print axioms clause_count
#print axioms clause_width
#print axioms positions
#print axioms list_holds_iff
#print axioms list_count
#print axioms list_width

end Paper7.ExactOneCNF
