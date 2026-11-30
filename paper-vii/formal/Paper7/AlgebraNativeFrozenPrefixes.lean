import Paper7.AlgebraNativeFrozenWords
import Paper7.AlgebraNativeRowPrefixes

/-! Every finite mode/product prefix, probe and quotient jet projects
to its original nominal value. The scaled row prefixes then agree at
the nominal output precision plus the true maximum pole. -/

namespace Paper7.NativeShadow.Frozen

open NativeNetwork NativePackets NativeFinite NativeRow NativeProbes Polynomial
open scoped Polynomial BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R J : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  {N : Net A} (D : Order S A R) (G : Frozen S N) {p w : ℕ}
  (kids : (t : G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p w t))
  (correct : ∀t j β g,down (G.work_nominal p w t) (kids t j β g)=
    NativeWords.reduce A (G.index p t+1) (contraction (G.child D p t j β g)))

include correct in
theorem product_prefix (t : G.Point) (j : G.Probe) (β : G.Choice p t)
    (order : List (Fin 64)) (k : ℕ) :
    down (G.work_nominal p w t) (((order.take k).map (kids t j β)).prod)=
      (((order.take k).map (fun g=>NativeWords.reduce A (G.index p t+1)
        (contraction (G.child D p t j β g)))).prod) := by
  simp only [map_list_prod,List.map_map,Function.comp_def,correct]

include correct in
theorem mode_prefix (t : G.Point) (j : G.Probe) (order : List (G.Choice p t)) (k : ℕ) :
    down (G.work_nominal p w t) (((order.take k).map (fun β=>∏g,kids t j β g)).sum)=
      (((order.take k).map (fun β=>∏g,NativeWords.reduce A (G.index p t+1)
        (contraction (G.child D p t j β g)))).sum) := by
  simp only [map_list_sum,List.map_map,Function.comp_def,map_prod,correct]

noncomputable def nominalLocal (p : ℕ) (t : G.Point) :=
  retain (fun j=>NativeWords.reduce A (G.index p t+1) (D.coeff (G.probes t j)))
    (fun j=>∑β : G.Choice p t,∏g,NativeWords.reduce A (G.index p t+1)
      (contraction (G.child D p t j β g)))
    (NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)

noncomputable def nominalJet (p : ℕ) (i : Index G.a G.u (wires G.F.P)) :=
  (jets ((NativeWords.reduce A (G.index p i.1+1)).comp (D.coeff.comp D.base))
    i.1 (G.nominalLocal D p i.1)).coeff i.2.val

include correct in
theorem local_projection (t : G.Point) :
    (fun j=>down (G.work_nominal p w t) (G.localWords D p w kids t j))=G.nominalLocal D p t := by
  let z := fun j=>NativeWords.reduce A (G.work p w t) (D.coeff (G.probes t j))
  have sep : Separated z := by
    intro i j ne
    change IsUnit (NativeWords.reduce A _ _-NativeWords.reduce A _ _)
    rw [←map_sub]
    exact (G.probe_separated D t i j ne).map (NativeWords.reduce A _)
  have h := retain_map (down (G.work_nominal p w t)) z sep
    (fun j=>∑β : G.Choice p t,∏g,kids t j β g)
    (q:=NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)
  simpa only [localWords,nominalLocal,z,Function.comp_def,down_reduce,map_sum,map_prod,correct] using h

include correct in
theorem jet_projection (i : Index G.a G.u (wires G.F.P)) :
    down (G.work_nominal p w i.1) (G.jetWords D p w kids i)=G.nominalJet D p i := by
  rw [jetWords,nominalJet,←coeff_map,jets_map]
  have comp : (down (G.work_nominal p w i.1)).comp
      ((NativeWords.reduce A (G.work p w i.1)).comp (D.coeff.comp D.base))=
      (NativeWords.reduce A (G.index p i.1+1)).comp (D.coeff.comp D.base) := rfl
  rw [comp]
  have eqn := G.local_projection D kids correct i.1
  rw [show (⇑(down (G.work_nominal p w i.1)) ∘ G.localWords D p w kids i.1)=
    G.nominalLocal D p i.1 from eqn]

variable [Algebra TruncatedProbeMenu.Base A] [Fintype J]

noncomputable def nominalRepresentative (b : Module.Basis J TruncatedProbeMenu.Base A)
    (p : ℕ) (i : Index G.a G.u (wires G.F.P)) : A :=
  NativeWords.least b (G.index p i.1+1) (G.nominalJet D p i)

include correct in
theorem scaled_prefix (b : Module.Basis J TruncatedProbeMenu.Base A) (pw : p+1 ≤ w)
    (order : List (Index G.a G.u (wires G.F.P))) (k : ℕ) :
    down (Nat.add_le_add_left pw G.poleBudget)
      (rowPrefix (D.coeff.comp D.base) w (fun i=>G.work p w i.1)
        (fun i=>G.work_row p w i.1) (G.jetWords D p w kids) (order.take k))=
    NativeWords.reduce A (G.poleBudget+(p+1))
      (((order.take k).map (fun i=>(D.coeff.comp D.base) (scaled i)*G.nominalRepresentative D b p i)).sum) := by
  apply prefix_projection (D.coeff.comp D.base) pw (fun i=>G.work p w i.1)
    (fun i=>G.index p i.1+1) (fun i=>G.work_row p w i.1) (fun i=>G.work_nominal p w i.1)
  · intro i
    have h := coefficient_extra i.1 G.u_wires i.2
    unfold index
    omega
  · intro i
    rw [nominalRepresentative,NativeWords.least_correct]
    exact G.jet_projection D kids correct i

#print axioms product_prefix
#print axioms mode_prefix
#print axioms jet_projection
#print axioms scaled_prefix

end Paper7.NativeShadow.Frozen
