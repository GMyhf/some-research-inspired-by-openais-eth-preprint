import Paper7.AlgebraAdaptiveFourPorts
import Paper7.AlgebraPermissionFourInputs
import Paper7.AlgebraPermissionSubcubeFactors

/-! The true original weak-four-block restriction.  Dirac connectors preserve
the actual compulsory answers; selected physical bits are the only live signs,
and the immutable CNF count is the product of the two path choices. -/
namespace Paper7.AdaptiveFourBranch
open Finset CopyCuts AdaptivePureArcs PermissionSecretTour PermissionPureVertices
  PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret PermissionSecretSurvivors
  PermissionMarkedCube CycleCompletion PermissionSubcubeFactors
open scoped Classical BigOperators
variable {N K : ℕ} {Q O : Type} [Nonempty (Fin K)]

theorem models (root : Fin N) (P : Program (Edge N) K O) (z : Spanning (Fin N))
    (B : Finset (Fin N)) (c : Q → Port N K → Bool)
    (W : Witness (online P blank (law (physical N) z)).1 z B c)
    (positive : 0 < K) (large : 40 ≤ N)
    (small : beta*(avoided (online P blank (law (physical N) z)).1 z).card ≤ 9*N)
    (reserved : avoided (online P blank (law (physical N) z)).1 z ⊆ B) :
    ∃ inputs : (Index W → Bool → Bool) → Port N K → Bool,
      (∀ x, inspect P blank (inputs x)=online P blank (law (physical N) z)) ∧
      (∀ x t, inputs x (pin W reserved t)=x t.1 t.2) ∧
      (∀ x y a, (∀ t, pin W reserved t ≠ a) → inputs x a=inputs y a) ∧
      (∀ x, countCNF root (inputs x)=∏ i, ((x i false).toNat+(x i true).toNat)) := by
  let s := (online P blank (law (physical N) z)).1
  let I := Index W
  let F := prohibited s z
  let C := compelled s z
  have away (t : I×Fin 4) : port W t ∉ PermissionPureVertices.reserved z (bad F C) :=
    fun h => ports_pure W t (reserved h)
  have inner (i : I) (h : Bool×Fin 3) :
      ¬PermissionRepairVertices.banned F (port W (i,(HCSwitch.localArc h).1))
        (port W (i,(HCSwitch.localArc h).2)) := by
    intro ⟨e,he,eq⟩
    have same : e=physical N (pathArc W i h) := Subtype.ext (eq.trans (location W i h).symm)
    exact W.safe i.val i.property h (same ▸ he)
  obtain ⟨T,portEq,safe,ones⟩ := PermissionFourCompatible.exists_ring z F C (port W) large small
    (cardinal W) away (signs s z).1 (signs s z).2 inner
  let target (x : I → Bool → Bool) (e : Edge N) :=
    decide (HCSwitch.enabled T (chosen W) x e.val.1 e.val.2)
  let inputs (x : I → Bool → Bool) := fill s (rep s (liveArc W) (liveCopy W reserved)) (target x)
  have unused (t : I×Bool) : s (liveArc W t,liveCopy W reserved t)=none := unread W reserved t
  have fixed (x : I → Bool → Bool) (e : Edge N) (h : e ∈ closed s) : target x e=law (physical N) z e := by
    cases bit : law (physical N) z e with
    | true =>
      have hc : physical N e ∈ C := mem_map.mpr ⟨e,mem_filter.mpr ⟨h,bit⟩,rfl⟩
      exact decide_eq_true (ones _ hc (chosen W) x)
    | false =>
      have hf : physical N e ∈ F := mem_map.mpr ⟨e,mem_filter.mpr ⟨h,by simp [bit]⟩,rfl⟩
      exact decide_eq_false (fun allowed => safe _ _ allowed.1 ⟨physical N e,hf,rfl⟩)
  have realized (x : I → Bool → Bool) := PermissionMarkedCube.program (liveArc W) (liveCopy W reserved)
    P (law (physical N) z) positive unused (target x) (fixed x)
  have loc (i : I) (b : Bool) : (liveArc W (i,b)).val=HCSwitch.directed T i (b,chosen W i b) := by
    change (pathArc W i (b,chosen W i b)).val=_
    rw [location]
    simp only [HCSwitch.directed,HCSwitch.v,portEq]
  have values (x : I → Bool → Bool) (t : I×Bool) : target x (liveArc W t)=x t.1 t.2 := by
    apply Bool.eq_iff_iff.mpr
    change decide (HCSwitch.enabled T (chosen W) x (liveArc W t).val.1 (liveArc W t).val.2)=true ↔ _
    rw [loc t.1 t.2,decide_eq_true_eq]
    exact PermissionFourInputs.live T (chosen W) x t.1 t.2
  letI : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  refine ⟨inputs,fun x => (realized x).1,fun x t => ((realized x).2.2 t).trans (values x t),?_,?_⟩
  · intro x y a rest
    apply PermissionRepairedInputs.elsewhere s (liveArc W) (liveCopy W reserved) _ _ _ a rest
    intro e outside
    have off (i : I) (b : Bool) : e.val ≠ HCSwitch.directed T i (b,chosen W i b) :=
      fun eq => outside (i,b) (Subtype.ext ((loc i b).trans eq.symm))
    change decide (HCSwitch.enabled T (chosen W) x e.val.1 e.val.2)=
      decide (HCSwitch.enabled T (chosen W) y e.val.1 e.val.2)
    simp only [PermissionFourInputs.frozen T (chosen W) _ _ _ off]
  · intro x
    apply PermissionFourInputs.physical T (chosen W) root
      (fun u => T.spanning.apply_ne Set.nontrivial_univ (Set.mem_univ u)) x
    intro e
    exact ((realized x).2.1 e).trans (by simp only [target,decide_eq_true_eq])

theorem cube (root : Fin N) (P : Program (Edge N) K O) (z : Spanning (Fin N))
    (B : Finset (Fin N)) (c : Q → Port N K → Bool)
    (W : Witness (online P blank (law (physical N) z)).1 z B c)
    (positive : 0 < K) (large : 40 ≤ N)
    (small : beta*(avoided (online P blank (law (physical N) z)).1 z).card ≤ 9*N)
    (reserved : avoided (online P blank (law (physical N) z)).1 z ⊆ B) :
    ∃ R : Cube (Index W) (Port N K), R.pin=pin W reserved ∧
      (∀ x, inspect P blank (R.inputs x)=online P blank (law (physical N) z)) ∧
      (∀ x, countCNF root (R.inputs x)=∏ i, ((x i false).toNat+(x i true).toNat)) := by
  obtain ⟨inputs,same,live,frozen,count⟩ := models root P z B c W positive large small reserved
  exact ⟨⟨pin W reserved,inputs,live,frozen⟩,rfl,same,count⟩

#print axioms models
#print axioms cube
end Paper7.AdaptiveFourBranch
