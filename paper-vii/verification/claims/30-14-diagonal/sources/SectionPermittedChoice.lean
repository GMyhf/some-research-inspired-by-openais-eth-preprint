import SectionPhysicalCoreSupport
namespace Paper7.CP131CarrierOrder.SectionQuantifier
open DefinitionalCNF CNFCloning PermissionDiagonalSource
open PermissionDiagonalOriginal PermissionDiagonalOrder PermissionDiagonalGeometry
open PermissionUniversalAugmentedSize PermissionUniversalMarkedCNF PermissionUniversalPath
open PermissionUniversalSoft FinitePrecision
open scoped Classical
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V : Type} [Fintype V]

/-- A single fixed legal local chart is used throughout the cloned source construction. -/
abbrev cloneBy (F : CNF V) (r : Charts F) : CNF (Clone F) :=
  sourceBy F r ++ cycle F

omit [Fintype V] in
theorem erase_chosen (F : CNF V) (r : Charts F) :
    rename (fun c : Clone F=>c.1) (sourceBy F r)=F := by
  simp [rename,sourceBy,List.map_ofFn,alloc,owner,polarity,Function.comp_def]

omit [Fintype V] in
theorem chosen_source_iff (F : CNF V) (r : Charts F) (x : V → Bool) :
    Holds (sourceBy F r) (fun c => x c.1) ↔ Holds F x := by
  simpa only [erase_chosen,Function.comp_def] using
    (holds_rename (fun c : Clone F => c.1) (sourceBy F r) x).symm

theorem chosen_model_iff (F : CNF V) (r : Charts F) (y : Clone F → Bool) :
    Holds (cloneBy F r) y ↔
      y=(fun c => y (CNFCloning.root F c.1)) ∧ Holds F (fun v => y (CNFCloning.root F v)) := by
  rw [cloneBy,holds_append]
  constructor
  · rintro ⟨hs,hc⟩
    have he := funext (cycle_constant F y hc)
    refine ⟨he,?_⟩
    apply (chosen_source_iff F r _).mp
    convert hs using 1
    exact he.symm
  · rintro ⟨he,hs⟩
    rw [he];exact ⟨(chosen_source_iff F r _).mpr hs,constant_cycle F (fun v => y (CNFCloning.root F v))⟩

def chosen_models (F : CNF V) (r : Charts F) :
    {y : Clone F → Bool // Holds (cloneBy F r) y} ≃ {x : V → Bool // Holds F x} where
  toFun y := ⟨fun v=>y.val (CNFCloning.root F v), ((chosen_model_iff F r y.val).mp y.property).2⟩
  invFun x := ⟨fun c=>x.val c.1,(chosen_model_iff F r _).mpr ⟨rfl,x.property⟩⟩
  left_inv y := Subtype.ext ((chosen_model_iff F r y.val).mp y.property).1.symm
  right_inv _ := rfl

theorem chosen_width (F : CNF V) (r : Charts F) (h : ∀ c∈F,c.length≤3) :
    ∀ c ∈ cloneBy F r, c.length≤3 := by
  intro c mem
  rcases List.mem_append.mp mem with a|a
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp a
    simpa using h F[j] (List.getElem_mem _)
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp a
    simp

theorem chosen_positive (F : CNF V) (r : Charts F) :
    Function.Surjective (owner (cloneBy F r)) := by
  intro v
  have h : [(v,false),(next F v,true)] ∈ cloneBy F r := by
    apply List.mem_append_right _
    apply List.mem_ofFn.mpr
    exact ⟨Fintype.equivFin _ v,by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨i,hi,e⟩:=List.getElem_of_mem h
  let j : Fin (cloneBy F r)[i].length := ⟨0,by simp [e]⟩
  refine ⟨⟨⟨i,hi⟩,j⟩,?_⟩
  change ((cloneBy F r)[i][0]'j.isLt).1=v
  simp [e]

/-- Precisely the ordinary-count quantifier of the prose: one may choose any
legal parsimonious cloning chart and use the physical child of that fixed
core consistently. The receiver is applied to that core’s actual return word. -/
theorem count_child_on_chosen_core (F : CNF V) (r : Charts F) (rank p H dt : ℕ) :
    let n := Fintype.card V
    let A := cloneBy F r
    let j := n+1
    let w := sourceWidth A j p H dt
    PermissionUniversalPathRead.read w (n+2) (k₀ A j) (b₃ A j w) (b₅ A j) 0
      (Fintype.card (Position A)) (word A j w rank) =
      Fintype.card {x : V→Bool // Holds F x} := by
  let n := Fintype.card V
  let A := cloneBy F r
  let j := n+1
  let w := sourceWidth A j p H dt
  exact recovers A j w rank n _ (chosen_positive F r) (Fintype.card_congr (chosen_models F r))
    (PermissionUniversalFormula.limit F) (by omega) (precision A j p H dt)

theorem count_full_on_chosen_core (F : CNF V) (r : Charts F) (p H dt : ℕ) :
    let n := Fintype.card V
    let A := cloneBy F r
    let j := n+1
    let w := sourceWidth A j p H dt
    PermissionUniversalPathRead.read w (n+2) (k₀ A j)
      (PermissionDiagonalProbe.exterior A j w + b₃ A j w) (b₅ A j) 0
      (Fintype.card (Position A)) (PermissionDiagonalProbe.probe A j w) =
      Fintype.card {x : V→Bool // Holds F x} := by
  let n := Fintype.card V
  let A := cloneBy F r
  let j := n+1
  let w := sourceWidth A j p H dt
  change PermissionUniversalPathRead.read w (n+2) _ _ _ 0 _ (PermissionDiagonalProbe.probe A j w)=_
  have z : (2:Word w)^w=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
  have nil : (2:Word w)^(w+1)=0 := by rw [pow_succ,z,zero_mul]
  rw [PermissionDiagonalProbe.physical A j w w nil]
  have b := budget A j
  exact PermissionUniversalPathRead.original (formula A) n j (k₀ A j)
    (PermissionDiagonalProbe.exterior A j w+b₃ A j w) (b₅ A j) 0 (mass_ A j) w _
    (PermissionUniversalFormula.boolean_rows A (chosen_positive F r))
    (by rw [PermissionUniversalFormula.models,Fintype.card_congr (chosen_models F r)])
    (PermissionUniversalFormula.limit F) (by omega) b.1 b.2
    (by unfold mass_ PermissionUniversalSchedule.mass;positivity) (precision A j p H dt)

#print axioms chosen_models
#print axioms count_child_on_chosen_core
#print axioms count_full_on_chosen_core
end
end Paper7.CP131CarrierOrder.SectionQuantifier
