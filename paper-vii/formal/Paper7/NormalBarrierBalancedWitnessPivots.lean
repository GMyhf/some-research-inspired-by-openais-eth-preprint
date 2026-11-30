import Paper7.NormalBarrierBalancedWitnessSchedule
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A surjective binary linear projection has a full coordinate minor.
Extending a selected-coordinate assignment by zero and pinning the
remaining original inputs are explicit operations on the truth table. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPivots
open QuadraticVerifier WitnessSampling Module
open scoped BigOperators Classical

theorem coordinates_apply (z : Finset (Fin w)) (i : Fin w) :
    coordinates w z i = if i∈z then 1 else 0 := by
  by_cases h : i∈z <;> simp [coordinates,setWord,BalancedWitness.wordField,BalancedWitness.bitEquiv,h]

def insertWord (p : Fin w ↪ Fin N) (x : X w) (i : Fin N) : F :=
  if h : ∃ j, p j=i then x h.choose else 0

theorem insert_on (p : Fin w ↪ Fin N) (x : X w) (j : Fin w) : insertWord p x (p j)=x j := by
  have h : ∃ k, p k=p j := ⟨j,rfl⟩
  rw [insertWord,dif_pos h,p.injective h.choose_spec]

theorem insert_off (p : Fin w ↪ Fin N) (x : X w) (i : Fin N) (h : ¬∃ j, p j=i) :
    insertWord p x i=0 := dif_neg h

def insertLinear (p : Fin w ↪ Fin N) : X w →ₗ[F] X N where
  toFun := insertWord p
  map_add' x y := by ext i; by_cases h : ∃ j, p j=i <;> simp [insertWord,h]
  map_smul' a x := by ext i; by_cases h : ∃ j, p j=i <;> simp [insertWord,h]

theorem insert_basis (p : Fin w ↪ Fin N) (j : Fin w) :
    insertLinear p (Pi.basisFun F (Fin w) j) = Pi.basisFun F (Fin N) (p j) := by
  ext i
  by_cases h : ∃ k, p k=i
  · obtain ⟨k,rfl⟩ := h
    change insertWord p _ (p k) = _
    rw [insert_on]
    by_cases same : j=k
    · subst k; simp [Pi.basisFun_apply]
    · have hn : p j≠p k := fun e => same (p.injective e)
      simp [Pi.basisFun_apply,same,hn]
  · change insertWord p _ i = _
    rw [insert_off _ _ _ h]
    have hn : p j≠i := fun e => h ⟨j,e⟩
    simp [Pi.basisFun_apply,hn]

theorem full_minor (L : X N →ₗ[F] X w) (onto : Function.Surjective L) :
    ∃ (p : Fin w ↪ Fin N) (E : X w ≃ₗ[F] X w), ∀ x, L (insertLinear p x) = E x := by
  let cols := L ∘ (Pi.basisFun F (Fin N))
  have spans : Submodule.span F (Set.range cols) = ⊤ := by
    rw [show Set.range cols=L '' Set.range (Pi.basisFun F (Fin N)) from Set.range_comp _ _,
      ←Submodule.map_span,(Pi.basisFun F (Fin N)).span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr onto]
  obtain ⟨κ,a,ha,gen,li⟩ := exists_linearIndependent' F cols
  letI : Fintype κ := Fintype.ofInjective a ha
  let b := Basis.mk li ((gen.trans spans).ge)
  have cardinal : Fintype.card κ=w := by
    simpa only [X,Module.finrank_fin_fun] using (Module.finrank_eq_card_basis b).symm
  let e := Fintype.equivFinOfCardEq cardinal
  let p : Fin w ↪ Fin N := e.symm.toEmbedding.trans ⟨a,ha⟩
  let b' := b.reindex e
  refine ⟨p,b'.equivFun.symm,?_⟩
  have eq : L.comp (insertLinear p) = b'.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun F (Fin w)).ext
    intro j
    rw [LinearMap.comp_apply,insert_basis]
    have image : b' j = L (Pi.basisFun F (Fin N) (p j)) := by
      rw [show b' j = b (e.symm j) from b.reindex_apply e j,Basis.mk_apply]
      rfl
    rw [←image]
    apply b'.equivFun.injective
    rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    ext i
    rw [b'.equivFun_self,Pi.basisFun_apply,Pi.single_apply]
    simp [eq_comm]
  exact DFunLike.congr_fun eq

def freeSet (p : Fin w ↪ Fin N) : Finset (Fin N) := Finset.univ.map p

def pinned (p : Fin w ↪ Fin N) (origin : Finset (Fin N)) (z : Finset (Fin w)) :
    Finset (Fin N) := (z.map p) ∪ (origin \ freeSet p)

theorem pinned_coordinates (p : Fin w ↪ Fin N) (origin : Finset (Fin N)) (z : Finset (Fin w)) :
    coordinates N (pinned p origin z) = insertLinear p (coordinates w z) + coordinates N (origin \ freeSet p) := by
  ext i
  by_cases h : ∃ j, p j=i
  · obtain ⟨j,rfl⟩ := h
    have free : p j ∈ freeSet p := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    simp only [coordinates_apply,pinned,Finset.mem_union,Finset.mem_sdiff,free,not_true_eq_false,
      and_false,or_false,if_false,Pi.add_apply,add_zero,Finset.mem_map']
    exact (coordinates_apply z j).symm.trans (insert_on p (coordinates w z) j).symm
  · have off : i ∉ z.map p := fun m => by obtain ⟨j,_,e⟩ := Finset.mem_map.mp m; exact h ⟨j,e⟩
    have zero : insertLinear p (coordinates w z) i=0 := insert_off _ _ _ h
    simp [coordinates_apply,pinned,off,zero]

theorem origin_in_chart (p : Fin w ↪ Fin N) (origin : Finset (Fin N)) :
    ∃ z, pinned p origin z=origin := by
  refine ⟨Finset.univ.filter (fun j => p j ∈ origin),?_⟩
  ext i
  by_cases h : ∃ j, p j=i
  · obtain ⟨j,rfl⟩ := h
    have free : p j∈freeSet p := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    simp [pinned,free]
  · have off : i ∉ freeSet p := fun m => by obtain ⟨j,_,e⟩ := Finset.mem_map.mp m; exact h ⟨j,e⟩
    have absent : i∉(Finset.univ.filter (fun j => p j∈origin)).map p :=
      fun m => by obtain ⟨j,_,e⟩ := Finset.mem_map.mp m; exact h ⟨j,e⟩
    simp [pinned,off,absent]

end Paper7.NormalBarrier.WitnessPivots

#print axioms Paper7.NormalBarrier.WitnessPivots.full_minor
#print axioms Paper7.NormalBarrier.WitnessPivots.pinned_coordinates
