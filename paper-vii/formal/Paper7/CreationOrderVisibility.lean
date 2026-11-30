import Paper7.CreationOrderSchedule
import Paper7.FinitePrecisionPromiseCoordinates

/-! Visibility through the creation width and exact stabilization at the
conductor of the incoming order. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
variable {S:Type*}

def envelope (A:Order S) (c:ℕ) : Order S where
  carrier := {z | ∃v∈A,∀s,reduce c (z s)=reduce c (v s)}
  algebraMap_mem' r := ⟨_,A.algebraMap_mem r,fun _=>rfl⟩
  add_mem' := by
    rintro x y ⟨v,hv,ex⟩ ⟨u,hu,ey⟩
    exact ⟨v+u,A.add_mem hv hu,fun s=>by simp only [Pi.add_apply,map_add,ex,ey]⟩
  mul_mem' := by
    rintro x y ⟨v,hv,ex⟩ ⟨u,hu,ey⟩
    exact ⟨v*u,A.mul_mem hv hu,fun s=>by simp only [Pi.mul_apply,map_mul,ex,ey]⟩

theorem envelope_iff (A:Order S) (c:ℕ) (z:S→Base) :
    z∈envelope A c ↔ ∃ v∈A,∃u:S→Base,z=v+scale c u := by
  constructor
  · rintro ⟨v,hv,h⟩
    have d (s:S) := (reduce_zero_iff c (z s-v s)).mp (by rw [map_sub,h s,sub_self])
    choose u hu using d
    exact ⟨v,hv,u,funext fun s=>by change z s=v s+(2:Base)^c*u s;rw [←hu];ring⟩
  · rintro ⟨v,hv,u,rfl⟩
    refine ⟨v,hv,fun s=>?_⟩
    have hz := (reduce_zero_iff c ((2:Base)^c*u s)).mpr (dvd_mul_right _ _)
    change reduce c (v s+(2:Base)^c*u s)=_
    rw [map_add,hz,add_zero]

def K (A:Order S) (c:ℕ) := joint A (universal c 0)

theorem inclusions (A:Order S) (c:ℕ) : A≤K A c ∧ K A c≤envelope A c := by
  refine ⟨keep_mem _ _,Algebra.adjoin_le ?_⟩
  intro z mem
  rcases mem with hv|hs
  · change scale 0 z ∈ A at hv
    have e : scale 0 z=z := by funext s;simp [scale]
    exact ⟨z,e ▸ hv,fun _=>rfl⟩
  · obtain ⟨f,_,⟨v,hv,ef⟩,rfl⟩ := hs
    exact ⟨v,hv,fun s=>by change reduce c ((f s).val:Base)=_;rw [map_natCast,ZMod.natCast_zmod_val];exact (ef s).symm⟩

theorem visible (A:Order S) {c w:ℕ} (width:w≤c) (f:S→Word w) :
    Represents (K A c) w f ↔ Represents A w f := by
  constructor
  · rintro ⟨z,hz,ez⟩
    obtain ⟨v,hv,ev⟩ := (inclusions A c).2 hz
    refine ⟨v,hv,fun s=>?_⟩
    have e := congrArg (narrow width) (ev s)
    rw [reduce_narrow,reduce_narrow] at e
    exact e.symm.trans (ez s)
  · rintro ⟨v,hv,ev⟩
    exact ⟨v,(inclusions A c).1 hv,ev⟩

theorem stable (A:Order S) {c:ℕ} (contains : ∀u:S→Base,scale c u ∈ A) : K A c=A := by
  apply le_antisymm _ (inclusions A c).1
  intro z hz
  obtain ⟨v,hv,u,rfl⟩ := (envelope_iff A c z).mp ((inclusions A c).2 hz)
  exact A.add_mem hv (contains u)

variable [Fintype S]

def conductor {A:Order S} (t:Coordinates A.toSubmodule) := Finset.univ.sup t.depth

theorem conductor_iff {A:Order S} (t:Coordinates A.toSubmodule) (c:ℕ) :
    conductor t≤c ↔ ∀u:S→Base,scale c u∈A := by
  classical
  constructor
  · intro h u
    apply (t.membership _).mpr
    intro i
    rw [t.scale_eq]
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow _ ((Finset.le_sup (s:=Finset.univ) (f:=t.depth) (Finset.mem_univ i)).trans h)
  · intro h
    apply Finset.sup_le
    intro i _
    exact t.depth_bound c h i

theorem stable_at_conductor {A:Order S} (t:Coordinates A.toSubmodule) {c:ℕ} (hc:conductor t≤c) :
    K A c=A := stable _ ((conductor_iff t c).mp hc)

#print axioms inclusions
#print axioms visible
#print axioms stable_at_conductor

end Paper7.CreationOrder
