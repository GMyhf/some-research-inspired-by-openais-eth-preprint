import Paper7.FinitePrecisionPromisePID
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! Smith coordinates exist for every full dyadic lattice produced by the
actual point table. They diagonalize saturation on that same lattice. -/

namespace Paper7.PromisePrecision

open TruncatedProbeMenu (Base)
open scoped BigOperators

variable {S : Type*}

structure Coordinates (A:Submodule Base (S→Base)) where
  change : (S→Base)≃ₗ[Base](S→Base)
  depth : S→ℕ
  membership : ∀v:S→Base,v∈A ↔ ∀i,(2:Base)^(depth i)∣change v i

theorem scale_linear {T:Type*} (L:(S→Base)→ₗ[Base](T→Base)) (a:ℕ) (v:S→Base) :
    L (scale a v)=scale a (L v) := map_smul L ((2:Base)^a) v

theorem Coordinates.scale_eq {A:Submodule Base (S→Base)} (c:Coordinates A) (a:ℕ) (v:S→Base) :
    c.change (scale a v)=scale a (c.change v) := scale_linear c.change.toLinearMap a v

theorem Coordinates.quotient_iff {A:Submodule Base (S→Base)} (c:Coordinates A) (a:ℕ) (v:S→Base) :
    scale a v∈A ↔ ∀i,(2:Base)^(c.depth i-a)∣c.change v i := by
  rw [c.membership,c.scale_eq]
  exact forall_congr' fun i=>divided_coordinate _ _ _

theorem base_power_order (t a:ℕ) : (2:Base)^t∣(2:Base)^a ↔ t≤a := by
  refine ⟨fun hd=>?_,fun h=>pow_dvd_pow _ h⟩
  by_contra! hh
  have hdiv := (pow_dvd_pow (2:Base) hh).trans hd
  have hz := (reduce_zero_iff (a+1) ((2:Base)^a)).mpr hdiv
  have hm : ((2^a:ℕ):FinitePrecision.Word (a+1))=0 := by
    simpa only [map_pow,show TruncatedProbeMenu.reduce (a+1) (2:Base)=2 from map_natCast _ 2,
      Nat.cast_pow,Nat.cast_ofNat] using hz
  have hnat := Nat.le_of_dvd (Nat.two_pow_pos a) ((ZMod.natCast_eq_zero_iff _ _).mp hm)
  rw [pow_succ] at hnat;have := Nat.two_pow_pos a;omega

theorem Coordinates.depth_bound {A:Submodule Base (S→Base)} (c:Coordinates A) (C:ℕ)
    (hc:∀v,scale C v∈A) (i:S) : c.depth i≤C := by
  classical
  let e:=c.change.symm (Pi.single i (1:Base))
  have h:=(c.membership _).mp (hc e) i
  rw [c.scale_eq] at h
  change (2:Base)^_∣(2:Base)^C*c.change e i at h
  rw [show c.change e=Pi.single i (1:Base) from c.change.apply_symm_apply _,Pi.single_eq_same,mul_one] at h
  exact (base_power_order _ _).mp h

theorem coordinates_exist [Fintype S] [DecidableEq S] (A:Submodule Base (S→Base)) (C:ℕ)
    (hc:∀v,scale C v∈A) : Nonempty (Coordinates A) := by
  classical
  let b:=Pi.basisFun Base S
  have hr : Module.finrank Base A=Module.finrank Base (S→Base) := by
    refine le_antisymm A.finrank_le ?_
    let L:=((LinearMap.lsmul Base (S→Base)) ((2:Base)^C)).codRestrict A hc
    refine L.finrank_le_finrank_of_injective (fun x y h=>?_ )
    funext i
    exact mul_left_cancel₀ (two_pow_ne_zero C) (congrFun (congrArg Subtype.val h) i)
  obtain ⟨topB,d,bottomB,hb⟩:=A.exists_smith_normal_form_of_rank_eq b hr
  have hd (i:S) : d i≠0 := by
    intro h
    apply bottomB.ne_zero i
    exact Subtype.ext (by rw [hb,h,zero_smul];rfl)
  choose t ht using fun i=>base_power_associated (d i) (hd i)
  refine ⟨topB.equivFun,t,fun x=>?_⟩
  have hm : x∈A ↔ ∀i,d i∣topB.repr x i := by
    simp_rw [bottomB.mem_submodule_iff',hb]
    have he (f:S→Base) (i:S) : topB.repr (∑j:S,f j • d j • topB j) i=d i*f i := by
      simp only [←MulAction.mul_smul,topB.repr_sum_self,mul_comm]
    constructor
    · rintro ⟨f,rfl⟩ i;exact ⟨f i,he f i⟩
    · intro h
      choose f hf using h
      exact ⟨f,topB.ext_elem fun i=>(hf i).trans (he f i).symm⟩
  exact hm.trans (forall_congr' fun i=>(ht i).dvd_iff_dvd_left.symm)

variable {I : Type*} [Fintype S] [DecidableEq S]

theorem schedule_conductor (raw:I→S→ℤ) (hd:DistinctRows raw) (L:List ℕ) (v:S→Base) :
    scale (conductorBound raw hd) v∈scheduleOrder raw L := by
  induction L with
  | nil => exact conductor_mem raw hd v
  | cons a L ih => exact phase_includes a _ ih

theorem schedule_coordinates (raw:I→S→ℤ) (hd:DistinctRows raw) (L:List ℕ) :
    ∃c:Coordinates (scheduleOrder raw L).toSubmodule,∀i,c.depth i≤conductorBound raw hd := by
  obtain ⟨c⟩:=coordinates_exist (scheduleOrder raw L).toSubmodule (conductorBound raw hd) (schedule_conductor raw hd L)
  exact ⟨c,c.depth_bound _ (schedule_conductor raw hd L)⟩

#print axioms coordinates_exist
#print axioms schedule_coordinates
#print axioms Coordinates.quotient_iff

end Paper7.PromisePrecision
