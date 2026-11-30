import Paper7.AlgebraPermissionRepairedPorts
import Paper7.AlgebraPermissionCompatibleRing

/-! Construct the repaired switches from precisely the two marked
physical owners per accepted quadruple. Every internal arc in either
traversal is proved available on the transcript. -/

namespace Paper7.PermissionSelectedRepair

open Finset PermissionSecretTour PermissionPureVertices PermissionRepairVertices
  PermissionBundleFrame PermissionPhysicalSecret PermissionSecretSurvivors
  PermissionRepairedPorts CopyCuts CycleCompletion
open scoped Classical BigOperators

variable {N k K : ℕ} (fit:6*k≤N) (σ:Equiv.Perm (Fin N)) (marks:Fin k→PairRounding.Option (Fin K))
  (s:Frame (Edge N) K) (z:Spanning (Fin N)) (core:Finset (Fin N))

noncomputable def removed := avoided s z∪core
noncomputable abbrev Blocks := selected fit σ marks s (removed s z core)

theorem original_arc (i:Blocks fit σ marks s z core) (b:Bool) :
    ¬banned (prohibited s z) (four fit σ i.val (if b then 2 else 0)) (four fit σ i.val (if b then 3 else 1)) := by
  have h := (mem_filter.mp (allowed fit σ marks s (removed s z core) i b)).2.2.1
  rintro ⟨e,he,data⟩
  obtain ⟨a,ha,eq⟩ := mem_map.mp he
  have ar : a=(pin fit σ marks i.val b).1 := Subtype.ext
    ((congrArg Subtype.val eq).trans (data.trans (pin_four fit σ marks i.val b).symm))
  exact h (ar ▸ (mem_filter.mp ha).1)

theorem ports (small : beta*(avoided s z).card≤9*N) (reserve : 1000*core.card≤N) (size:k≤N/20) :
    ∃ p : Blocks fit σ marks s z core × Fin 6 ↪ Fin N,
      (∀ t,p t∉removed s z core) ∧
      (∀ i j b,¬banned (prohibited s z) (p (i,Fin.castSucc j)) (p (i,PermissionRepairSwitch.dest j b))) ∧
      (∀ i b,(pin fit σ marks i.val b).1.val=
        (p (i,(PermissionRepairSwitch.tail b).castSucc),p (i,PermissionRepairSwitch.head b))) := by
  let I := Blocks fit σ marks s z core
  let D := removed s z core
  let F := prohibited s z
  let v (i:I) (j:Fin 4) := four fit σ i.val j
  have pure_ (i:I) (j:Fin 4) : v i j∉D := clean fit σ marks s D i j
  have vdeg (i:I) (j:Fin 4) : beta*degree F (v i j)≤N := by
    have under : v i j∉avoided s z := fun h=>pure_ i j (mem_union_left _ h)
    simpa only [Fintype.card_fin] using (pure z F (compelled s z) _ under).2
  have arena : beta*D.card≤1010*N := by
    have tot := Nat.mul_le_mul_left beta (card_union_le (avoided s z) core)
    rw [Nat.mul_add] at tot
    change beta*(avoided s z∪core).card≤_
    unfold beta at *;omega
  have lim : Fintype.card I≤N/20 := by
    change Fintype.card (selected fit σ marks s D)≤N/20
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans ((Fintype.card_fin k).le.trans size)
  obtain ⟨f,ok⟩ := pairs F D v vdeg arena lim
  have vinj : Function.Injective (fun t:I×Fin 4=>v t.1 t.2) := by
    intro x y eq
    have w := four_inj fit σ (a₁:=(x.1.val,x.2)) (a₂:=(y.1.val,y.2)) eq
    exact Prod.ext (Subtype.ext (congrArg (fun t:Fin k×Fin 4=>t.1) w)) (congrArg (fun t:Fin k×Fin 4=>t.2) w)
  let p : I×Fin 6↪Fin N := ⟨build v f,unique v f vinj (fun i b=>(ok i b).2.1)⟩
  refine ⟨p,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    change (slot j).elim (v i) (fun b=>f (i,b))∉D
    cases e : slot j with
    | inl a => exact pure_ i a
    | inr b => exact (ok i b).1
  · intro i j b
    have live₀ := original_arc fit σ marks s z core i false
    have live₁ := original_arc fit σ marks s z core i true
    change ¬banned F (v i 0) (v i 1) at live₀
    change ¬banned F (v i 2) (v i 3) at live₁
    have links (b:Bool) (j:Fin 4) := (ok i b).2.2 j
    fin_cases j <;> cases b <;>
      first | exact live₀ | exact live₁ | exact (links _ _).1 | exact (links _ _).2
  · intro i b
    cases b <;> exact pin_four fit σ marks i.val _

#print axioms original_arc
#print axioms ports
end Paper7.PermissionSelectedRepair
