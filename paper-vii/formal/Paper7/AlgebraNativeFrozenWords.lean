import Paper7.AlgebraFrozenRecursion
import Paper7.AlgebraNativeQuotientJets
import Paper7.AlgebraNativeFiniteRow

/-! The finite-word evaluation of one original frozen Appendix D node.
The modes, creation precisions, child graphs and public probes are the
original ones. Extra working precision changes only the word types. -/

namespace Paper7.NativeShadow.Frozen

open NativeNetwork NativePackets NativeCongruence NativeProbes NativeRow NativeFinite Polynomial Finset
open scoped Polynomial BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R J : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base A] [Fintype J] {N : Net A}
  (D : Order S A R) (G : Frozen S N)

noncomputable def poleBudget : ℕ := NativeRow.budget G.a G.u (wires G.F.P)
noncomputable def work (p w : ℕ) (t : G.Point) : ℕ := max (G.index p t+1) (G.poleBudget+w)

omit [CommRing A] [Algebra TruncatedProbeMenu.Base A] in
theorem work_nominal (p w : ℕ) (t : G.Point) : G.index p t+1 ≤ G.work p w t := le_max_left _ _
omit [CommRing A] [Algebra TruncatedProbeMenu.Base A] in
theorem work_row (p w : ℕ) (t : G.Point) : G.poleBudget+w ≤ G.work p w t := le_max_right _ _

noncomputable def localWords (p w : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p w t))
    (t : G.Point) : Fin (NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)→NativeWords.Word A (G.work p w t) :=
  retain (fun j=>NativeWords.reduce A (G.work p w t) (D.coeff (G.probes t j)))
    (fun j=>∑β : G.Choice p t,∏g,kids t j β g) _

noncomputable def jetWords (p w : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p w t))
    (i : Index G.a G.u (wires G.F.P)) : NativeWords.Word A (G.work p w i.1) :=
  (jets ((NativeWords.reduce A _).comp (D.coeff.comp D.base)) i.1 (G.localWords D p w kids i.1)).coeff i.2.val

noncomputable def finiteOutput (b : Module.Basis J TruncatedProbeMenu.Base A) (p w : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p w t)) :=
  output b (D.coeff.comp D.base) w (fun i=>G.work p w i.1)
    (fun i=>G.work_row p w i.1) (G.jetWords D p w kids)

omit [Algebra TruncatedProbeMenu.Base A] [Algebra ℚ R] in
theorem retain_map {n q : ℕ} (φ : A→+*R) (z : Fin n→A) (sep : Separated z) (x : Fin n→A) :
    (fun j : Fin q=>φ (retain z x q j))=retain (φ ∘ z) (φ ∘ x) q := by
  funext j
  simp only [retain,interpolate,finset_sum_coeff,coeff_C_mul,map_sum,map_mul,
    ←NativeCongruence.basis_map φ z sep,coeff_map,Function.comp_apply]

noncomputable def localLifts (p : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→A) (t : G.Point) :=
  retain (D.coeff ∘ G.probes t) (fun j=>∑β : G.Choice p t,∏g,kids t j β g)
    (NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)

noncomputable def jetLifts (p : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→A)
    (i : Index G.a G.u (wires G.F.P)) : A :=
  (jets (D.coeff.comp D.base) i.1 (G.localLifts D p kids i.1)).coeff i.2.val

omit [Algebra TruncatedProbeMenu.Base A] in
theorem probe_separated (t : G.Point) : Separated (D.coeff ∘ G.probes t) := by
  intro i j ne
  change IsUnit (D.coeff _-D.coeff _)
  rw [←map_sub]
  exact (G.separated t i j ne).map D.coeff

omit [Algebra TruncatedProbeMenu.Base A] in
theorem localWords_reduce (p w : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→A) (t : G.Point) :
    G.localWords D p w (fun t j β g=>NativeWords.reduce A (G.work p w t) (kids t j β g)) t=
      fun j=>NativeWords.reduce A (G.work p w t) (G.localLifts D p kids t j) := by
  have h := retain_map (φ:=NativeWords.reduce A (G.work p w t)) (D.coeff ∘ G.probes t)
    (G.probe_separated D t) (fun j=>∑β : G.Choice p t,∏g,kids t j β g)
    (q:=NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)
  simpa only [localWords,localLifts,Function.comp_def,map_sum,map_prod] using h.symm

omit [Algebra TruncatedProbeMenu.Base A] in
theorem jetWords_reduce (p w : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→A)
    (i : Index G.a G.u (wires G.F.P)) :
    G.jetWords D p w (fun t j β g=>NativeWords.reduce A (G.work p w t) (kids t j β g)) i=
      NativeWords.reduce A (G.work p w i.1) (G.jetLifts D p kids i) := by
  rw [jetWords,localWords_reduce,jetLifts,←coeff_map]
  rw [jets_map]
  rfl

omit [Algebra TruncatedProbeMenu.Base A] in
theorem quotient_assemble (p : ℕ)
    (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→A) :
    (∑i : Index G.a G.u (wires G.F.P),algebraMap ℚ R (coefficient (wires G.F.P) i.1 i.2)*
      D.embed (G.jetLifts D p kids i))=
      G.assemble D p (fun t j β g=>D.embed (kids t j β g)) := by
  rw [Fintype.sum_sigma]
  unfold assemble NativeHermite.recover
  apply sum_congr rfl
  intro t _
  have comm : D.embed.comp (D.coeff.comp D.base)=(algebraMap ℚ R).comp NativeCauchy.rationalMap :=
    D.rational
  have jm := jets_map (D.coeff.comp D.base) D.embed t (G.localLifts D p kids t)
  rw [comm] at jm
  have lm := retain_map D.embed (D.coeff ∘ G.probes t) (G.probe_separated D t)
    (fun j=>∑β : G.Choice p t,∏g,kids t j β g)
    (q:=NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)
  have je (j : Fin (NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)) :
      D.embed (G.jetLifts D p kids ⟨t,j⟩)=
        (jets ((algebraMap ℚ R).comp NativeCauchy.rationalMap) t
          (fun j=>D.embed (G.localLifts D p kids t j))).coeff j.val := by
    rw [jetLifts,←coeff_map,jm]
    rfl
  simp only [je]
  rw [quotient_row]
  apply sum_congr rfl
  intro j _
  congr 1
  have ll := congrFun lm j
  simpa only [localLifts,Function.comp_def,map_sum,map_prod] using ll

#print axioms localWords_reduce
#print axioms quotient_assemble

end Paper7.NativeShadow.Frozen
