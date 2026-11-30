import Paper7.AlgebraPermissionSelectedRepair
import Paper7.AlgebraPermissionRepairedInputs

/-! The actual permission subcube after arbitrary deterministic inspection.
All non-designated physical signs are constant across inputs. The original
CNF on each assignment counts exactly the compatible repaired traversals. -/

namespace Paper7.PermissionRetainedModels

open Finset PermissionSecretTour PermissionPureVertices PermissionRepairVertices
  PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret PermissionSecretSurvivors
  PermissionRepairedPorts PermissionSelectedRepair PermissionMarkedCube CopyCuts CycleCompletion
open scoped Classical BigOperators

variable {N k K : ℕ} {O : Type} [Nonempty (Fin K)]
    (root:Fin N) (P:Program (Edge N) K O) (z:Spanning (Fin N))
    (fit:6*k≤N) (σ:Equiv.Perm (Fin N)) (marks:Fin k→PairRounding.Option (Fin K))
    (core:Finset (Fin N))

noncomputable abbrev frame := (online P blank (law (physical N) z)).1
noncomputable abbrev Index := Blocks fit σ marks (frame P z) z core

theorem original (positive:0<K) (large:40≤N) (small:beta*(avoided (frame P z) z).card≤9*N)
    (reserve:1000*core.card≤N) (size:k≤N/20) :
    let I := Index P z fit σ marks core
    ∃ inputs : (I→Bool→Bool)→Port N K→Bool,
      (∀x,inspect P blank (inputs x)=online P blank (law (physical N) z)) ∧
      (∀x (i:I) b,inputs x (pin fit σ marks i.val b)=x i b) ∧
      (∀x y a,(∀(i:I) b,pin fit σ marks i.val b≠a) → inputs x a=inputs y a) ∧
      (∀x,countCNF root (inputs x)=∏i,((x i false).toNat+(x i true).toNat)) := by
  let s := frame P z
  let D := removed s z core
  let I := Index P z fit σ marks core
  let F := prohibited s z
  let C := compelled s z
  obtain ⟨p,exclude,arcs,loc⟩ := ports fit σ marks s z core small reserve size
  have away (t:I×Fin 6) : p t∉reserved z (bad F C) := fun h=>exclude t (mem_union_left _ h)
  have many : Fintype.card I≤N/20 := by
    change Fintype.card (selected fit σ marks s D)≤_
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans ((Fintype.card_fin k).le.trans size)
  obtain ⟨T,port,safe,ones⟩ := PermissionCompatibleRing.exists_ring z F C p large small many away
    (signs s z).1 (signs s z).2 arcs
  let a : I×Bool↪Edge N := ⟨fun t=>(pin fit σ marks t.1.val t.2).1,by
    intro x y h
    have same := SixPorts.unique fit σ (a₁:=(x.1.val,x.2)) (a₂:=(y.1.val,y.2)) h
    exact Prod.ext (Subtype.ext (congrArg (fun t:Fin k×Bool=>t.1) same)) (congrArg (fun t:Fin k×Bool=>t.2) same)⟩
  let owner (t:I×Bool) := (pin fit σ marks t.1.val t.2).2
  let target (x:I→Bool→Bool) (e:Edge N) := decide (PermissionRepairSwitch.enabled T x e.val.1 e.val.2)
  let inputs (x:I→Bool→Bool) := fill s (rep s a owner) (target x)
  have unused (t:I×Bool) : s (a t,owner t)=none := (mem_filter.mp (allowed fit σ marks s D t.1 t.2)).2.1
  have fixed (x:I→Bool→Bool) (e:Edge N) (h:e∈closed s) : target x e=law (physical N) z e := by
    cases bit : law (physical N) z e with
    | true =>
      have hc : physical N e∈C := mem_map.mpr ⟨e,mem_filter.mpr ⟨h,bit⟩,rfl⟩
      exact decide_eq_true (ones _ hc x)
    | false =>
      have hf : physical N e∈F := mem_map.mpr ⟨e,mem_filter.mpr ⟨h,by simp [bit]⟩,rfl⟩
      exact decide_eq_false (fun permitted=>safe e.val.1 e.val.2 permitted.1 ⟨physical N e,hf,rfl⟩)
  have realized (x:I→Bool→Bool) := PermissionMarkedCube.program a owner P (law (physical N) z) positive unused (target x) (fixed x)
  have location (i:I) (b:Bool) : (pin fit σ marks i.val b).1.val=
      (SixSwitch.v T i (PermissionRepairSwitch.tail b).castSucc,SixSwitch.v T i (PermissionRepairSwitch.head b)) := by
    simpa only [SixSwitch.v,port] using loc i b
  have values (x:I→Bool→Bool) (i:I) (b:Bool) : target x (a (i,b))=x i b := by
    apply Bool.eq_iff_iff.mpr
    change decide (PermissionRepairSwitch.enabled T x (pin fit σ marks i.val b).1.val.1 (pin fit σ marks i.val b).1.val.2)=true ↔ _
    rw [location,decide_eq_true_eq]
    exact PermissionRepairedInputs.live T x i b
  letI : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  refine ⟨inputs,fun x=>(realized x).1,fun x i b=>((realized x).2.2 (i,b)).trans (values x i b),?_,?_⟩
  · intro x y u rest
    apply PermissionRepairedInputs.elsewhere s a owner _ _ _ u (fun t=>rest t.1 t.2)
    intro e no
    have off (i:I) (b:Bool) : e.val ≠ (SixSwitch.v T i (PermissionRepairSwitch.tail b).castSucc,
        SixSwitch.v T i (PermissionRepairSwitch.head b)) :=
      fun eq=>no (i,b) (Subtype.ext ((location i b).trans eq.symm))
    change decide (PermissionRepairSwitch.enabled T x e.val.1 e.val.2)=decide (PermissionRepairSwitch.enabled T y e.val.1 e.val.2)
    simp only [PermissionRepairedInputs.frozen T _ _ _ off]
  · intro x
    apply PermissionRepairSwitch.physical T root (fun u=>T.spanning.apply_ne Set.nontrivial_univ (Set.mem_univ u)) x
    intro e
    exact ((realized x).2.1 e).trans (by simp only [target,decide_eq_true_eq])

#print axioms original
end Paper7.PermissionRetainedModels
