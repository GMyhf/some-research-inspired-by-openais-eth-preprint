import HighParityMeasured

namespace SharpETH.HighLaunch
open SharpETH.Compact
open NativeIncidenceEnvelope (scope)
set_option warningAsError true
set_option autoImplicit false

private theorem subset_scope (q : Query) (h : q.H→Bool) (row : q.Row)
    (i : q.live h) (hi : i∈scope (q.row h row)) :
    LiveDomain.embed (q.high h) i ∈ scope row := by
  obtain ⟨u,hu,hv⟩ := (NativeIncidenceEnvelope.scope_mem _ _).mp hi
  obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hu
  have pre := (NativeSupportParity.mem_stable ..).mp hS
  obtain ⟨U,hU,hUU,_⟩ := HighSubstitute.surviving_support pre.1
  have inU := LiveDomain.mem_project.mp hv
  rw [hUU] at inU
  exact (NativeIncidenceEnvelope.scope_mem _ _).mpr ⟨U,hU,(Finset.mem_sdiff.mp inU).1⟩

theorem live_term_width (q : Query) (h : q.H→Bool) (row : q.Row)
    (u : Finset (q.live h)) (hu : u∈q.row h row) :
    ∃ S∈row,u.card ≤ S.card := by
  obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hu
  have pre := (NativeSupportParity.mem_stable ..).mp hR
  obtain ⟨S,hS,eq,dis⟩ := HighSubstitute.surviving_support pre.1
  refine ⟨S,hS,?_⟩
  have c := congrArg Finset.card (LiveDomain.map_project (q.high h) R dis)
  rw [Finset.card_map] at c
  rw [c,eq]
  exact Finset.card_le_card (Finset.sdiff_subset)

private theorem length_filter_mono {V : Type} (rows : List V) (f g : V→Bool)
    (mono : ∀ r, f r=true → g r=true) :
    (rows.filter f).length ≤ (rows.filter g).length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    by_cases h : f r=true
    · simp [h, mono r h, ih]
    · cases hg : g r with
      | false => simp_all
      | true =>
        simp_all
        omega

def liveDegree (q : Query) (h : q.H→Bool) (i : q.live h) :=
  ((q.liveRows h).filter (fun row=>decide (i∈scope row))).length

/-- Restriction and re-normalization cannot create a live variable
incidence in a row where it was absent before branching. -/
theorem live_degree_le (q : Query) (h : q.H→Bool) (i : q.live h) :
    liveDegree q h i ≤ (q.rows.filter (fun row=>decide (LiveDomain.embed (q.high h) i∈scope row))).length := by
  unfold liveDegree Query.liveRows
  have sub : List.Sublist ((q.rows.map (q.row h)).filter (fun row=> !row.isEmpty))
      (q.rows.map (q.row h)) := List.filter_sublist
  apply ((sub.filter (fun row=>decide (i∈scope row))).length_le).trans
  rw [List.filter_map,List.length_map]
  exact length_filter_mono _ _ _ (fun row yes=>decide_eq_true
    (subset_scope q h row i (of_decide_eq_true yes)))

theorem measured_low_degree (a : BareParityInput) (h : a.scoped.high→Bool)
    (i : a.scoped.launch.live h) :
    liveDegree a.scoped.launch h i ≤ a.scoped.cutJob.cut := by
  let q := a.scoped.launch
  let v := LiveDomain.embed (q.high h) i
  have out : v∉q.high h := LiveDomain.embed_free _ _
  have notHigh : v∉a.scoped.high := by
    change v∉q.H
    rwa [high_eq q h] at out
  have lo : a.scoped.column v ≤ a.scoped.cutJob.cut := by
    by_contra! bad
    exact notHigh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)
  exact (live_degree_le q h i).trans lo

#print axioms live_term_width
#print axioms live_degree_le
#print axioms measured_low_degree
end SharpETH.HighLaunch
