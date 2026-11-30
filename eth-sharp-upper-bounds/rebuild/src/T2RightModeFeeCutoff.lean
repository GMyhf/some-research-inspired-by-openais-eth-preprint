import T2RightModeFeeMeasured

set_option autoImplicit false
noncomputable section
namespace SharpETH.HighLaunch
open SharpETH.Compact
open SharpETH.Ordinary (highRoot)
open NativeIncidenceEnvelope (scope scope_mem)
open NativeSourceCount (Incidence)
open CanonicalDegrees.Cutoff (ceilRatio ceilRatio_index)
open scoped BigOperators


private theorem row_fibre_card (q : NativeIncidenceEnvelope.Query) (i : Fin q.rows.length) :
    ((Finset.univ : Finset (Incidence q)).filter (fun e=>e.val.1=i)).card =
      (scope (q.rows.get i)).card := by
  classical
  let f : {e : Incidence q // e.val.1=i} ≃ {v : Fin q.n // v ∈ scope (q.rows.get i)} :=
    { toFun := fun e=> ⟨e.val.val.2, by
        have hp := e.val.property
        change (∃ t∈q.rows.get e.val.val.1, e.val.val.2∈t) at hp
        rw [e.property] at hp
        exact (scope_mem ..).mpr hp⟩
      invFun := fun v=> ⟨⟨(i,v.val),(scope_mem ..).mp v.property⟩,rfl⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext e.property.symm rfl
      right_inv := fun _=>rfl }
  have H := Fintype.card_congr f
  rw [Fintype.card_subtype, Fintype.card_subtype] at H
  have eq : (Finset.univ : Finset (Fin q.n)).filter (fun v=>v ∈ scope (q.rows.get i)) = scope (q.rows.get i) := by
    ext v
    simp
  rw [eq] at H
  exact H

private theorem col_fibre_card (q : NativeIncidenceEnvelope.Query) (v : Fin q.n) :
    ((Finset.univ : Finset (Incidence q)).filter (fun e=>e.val.2=v)).card =
      (q.rows.filter (fun r=>decide (v ∈ scope r))).length := by
  classical
  let f : {e : Incidence q // e.val.2=v} ≃ {i : Fin q.rows.length // v ∈ scope (q.rows.get i)} :=
    { toFun := fun e=> ⟨e.val.val.1, by
        have hp := e.val.property
        change (∃ t∈q.rows.get e.val.val.1, e.val.val.2∈t) at hp
        rw [e.property] at hp
        exact (scope_mem ..).mpr hp⟩
      invFun := fun i=> ⟨⟨(i.val,v),(scope_mem ..).mp i.property⟩,rfl⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl e.property.symm
      right_inv := fun _=>rfl }
  let xs := (List.finRange q.rows.length).filter (fun i=>decide (v ∈ scope (q.rows.get i)))
  have sx : xs.toFinset = (Finset.univ : Finset (Fin q.rows.length)).filter
      (fun i=>v ∈ scope (q.rows.get i)) := by
    ext i
    simp [xs]
  have H := Fintype.card_congr f
  rw [Fintype.card_subtype, Fintype.card_subtype, ← sx,
    List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at H
  change _ = xs.length at H
  conv_rhs => rw [← List.finRange_map_get q.rows,List.filter_map,List.length_map]
  exact H

/-- Actual scope measurement counts the live row/variable pairs of the
pre-branch physical query, once per source incidence. -/
theorem measured_scope_count_eq_incidence (a : Ingress) :
    a.cutJob.toScopeJob.total = Fintype.card (Incidence a.q) := by
  classical
  rw [scope_total]
  have eq :
      (∑ v : Fin a.q.n, ((Finset.univ : Finset (Incidence a.q)).filter
        (fun e=>e.val.2=v)).card) = Fintype.card (Incidence a.q) := by
    simpa only [Finset.mem_univ,Finset.filter_true,Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Incidence a.q))
        (Finset.univ : Finset (Fin a.q.n)) (fun e=>e.val.2)
  simp_rw [col_fibre_card] at eq
  exact eq

private theorem measured_scope_total_le (a : Ingress) (B : Nat)
    (h : ∀ r∈a.q.rows, (scope r).card ≤ B) :
    a.cutJob.toScopeJob.total ≤ a.q.rows.length*B := by
  classical
  rw [measured_scope_count_eq_incidence]
  have eq :
      (∑ i : Fin a.q.rows.length, ((Finset.univ : Finset (Incidence a.q)).filter
        (fun e=>e.val.1=i)).card) = Fintype.card (Incidence a.q) := by
    simpa only [Finset.mem_univ,Finset.filter_true,Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Incidence a.q))
        (Finset.univ : Finset (Fin a.q.rows.length)) (fun e=>e.val.1)
  rw [← eq]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a.q.rows.length)))
      (fun i _ => (row_fibre_card a.q i).trans_le (h _ (List.get_mem ..)))

/-- The denominator is the prebranch variable count measured by the actual
scope reader; branch restriction has not yet happened. -/
theorem measured_cutoff_cap (a : Ingress) (B R : Nat)
    (rows : a.q.rows.length ≤ R*a.q.n)
    (scopeCap : ∀ r∈a.q.rows, (scope r).card ≤ B) :
    a.cutJob.cut ≤ max 1 (R*B) * a.k := by
  have tot := (measured_scope_total_le a B scopeCap).trans (Nat.mul_le_mul_right B rows)
  have mean : ceilRatio a.cutJob.toScopeJob.total a.q.n ≤ R*B := by
    by_contra big
    have strict : R*B < ceilRatio a.cutJob.toScopeJob.total a.q.n := Nat.lt_of_not_ge big
    exact (not_lt_of_ge tot) (by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        (ceilRatio_index a.nz).mp strict)
  exact Nat.mul_le_mul_right a.k (max_le_max (le_refl _) mean)

private theorem normalized_scope_syntax (x : BareParityInput) (k L : Nat)
    (syn : QuerySyntax x.q k L) (r : List (Finset (Fin x.q.n)))
    (hr : r∈x.scoped.q.rows) : (scope r).card ≤ L*k := by
  change r ∈ x.q.rows.map (fun s => NativeSupportParity.stable s [] s) at hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have sub : scope (NativeSupportParity.stable s [] s) ⊆ scope s := by
    intro i hi
    obtain ⟨t,ht,hv⟩ := (scope_mem _ _).mp hi
    exact (scope_mem _ _).mpr ⟨t,((NativeSupportParity.mem_stable s [] s t).mp ht).1,hv⟩
  exact (Finset.card_le_card sub).trans
    ((NativeDescriptorMonomials.support_card_polylog _ k (syn.2 _ hs)).trans
      (Nat.mul_le_mul_right k (syn.1 _ hs)))

/-- The measured multiplier is the schedule's highRoot, distinct from
the uniform input term-size parameter k. -/
theorem bare_cutoff_syntax_cap (x : BareParityInput) (k L R : Nat)
    (rows : x.q.rows.length ≤ R*x.q.n) (syn : QuerySyntax x.q k L) :
    x.scoped.cutJob.cut ≤ max 1 (R*(L*k)) * highRoot (Nat.clog 2 x.q.n) := by
  apply measured_cutoff_cap x.scoped (L*k) R _ (normalized_scope_syntax x k L syn)
  simpa [BareParityInput.scoped, normalizedQuery] using rows

/-- The surviving right-side mode data use the prebranch measured
cutoff, not the ratio of the residual row/incidence counts. -/
theorem actual_right_width_by_raw_syntax (x : BareParityInput)
    (h : x.scoped.high → Bool) (a : NativeBucket.Width.NativeModeMetadata.Environment)
    (same : a.m.a.q = x.scoped.launch.modeQuery h) (g : Fin a.m.a.J)
    (k L R : Nat) (rows : x.q.rows.length ≤ R*x.q.n) (syn : QuerySyntax x.q k L) :
    (a.m.group true g (fun _ => false)).totalWidth ≤
      (NativeBucket.Width.NativeModeMetadata.rightSourceBucket (a.inp g)).varsBlock.b *
        (max 1 (R*(L*k)) * highRoot (Nat.clog 2 x.q.n)) := by
  exact (measured_residual_right_width x h a same g).trans
    (Nat.mul_le_mul_left _ (bare_cutoff_syntax_cap x k L R rows syn))

#print axioms actual_right_width_by_raw_syntax

#print axioms measured_scope_count_eq_incidence
#print axioms measured_cutoff_cap
#print axioms bare_cutoff_syntax_cap
end SharpETH.HighLaunch
