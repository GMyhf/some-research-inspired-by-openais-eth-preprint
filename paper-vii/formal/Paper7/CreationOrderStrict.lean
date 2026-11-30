import Paper7.CreationOrderIndicator

/-! On two scalar inputs differing by 2^(c+1), creation at width c adds
only constant vectors although the congruence envelope strictly enlarges the order. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)

def tied (c:ℕ) : Order Bool where
  carrier := {v | reduce c (v false)=reduce c (v true)}
  algebraMap_mem' _ := rfl
  add_mem' := by rintro x y hx hy;change reduce c (x false+y false)=_;rw [map_add,hx,hy,←map_add];rfl
  mul_mem' := by rintro x y hx hy;change reduce c (x false*y false)=_;rw [map_mul,hx,hy,←map_mul];rfl

def twoRaw (c:ℕ) : Unit→Bool→ℤ := fun _ s=>if s then 2^(c+1) else 0

theorem two_tied (c:ℕ) : evaluationOrder (twoRaw c)≤tied (c+1) := by
  apply Algebra.adjoin_le
  rintro v ⟨i,rfl⟩
  change reduce (c+1) ((twoRaw c i false:ℤ):Base)=reduce (c+1) ((twoRaw c i true:ℤ):Base)
  simp only [twoRaw,Bool.false_eq_true,if_false,if_true,Int.cast_zero,Int.cast_pow,Int.cast_ofNat,map_zero]
  exact ((reduce_zero_iff (c+1) _).mpr (dvd_refl _)).symm

theorem equal_at_creation {c:ℕ} {f:Bool→Word c} (hf:Represents (evaluationOrder (twoRaw c)) c f) :
    f false=f true := by
  obtain ⟨v,hv,ef⟩:=hf
  have h : reduce (c+1) (v false)=reduce (c+1) (v true) := two_tied c hv
  have small := congrArg (narrow (Nat.le_succ c)) h
  simpa only [reduce_narrow,ef] using small

theorem two_unchanged (c:ℕ) : K (evaluationOrder (twoRaw c)) c=evaluationOrder (twoRaw c) := by
  apply le_antisymm _ (inclusions _ _).1
  apply Algebra.adjoin_le
  intro v mem
  rcases mem with hv|sec
  · change scale 0 v ∈ evaluationOrder (twoRaw c) at hv
    convert hv using 1
    funext s;simp [scale]
  · obtain ⟨f,_,hf,rfl⟩:=sec
    have e := equal_at_creation hf
    convert (evaluationOrder (twoRaw c)).algebraMap_mem ((f true).val:Base) using 1
    funext s
    cases s
    · change ((f false).val:Base)=_
      rw [e];rfl
    · rfl

theorem strict_envelope (c:ℕ) :
    K (evaluationOrder (twoRaw c)) c < envelope (evaluationOrder (twoRaw c)) c := by
  apply lt_of_le_of_ne (inclusions _ _).2
  intro equal
  let e (s:Bool) : Base := if s then 1 else 0
  have outer : scale c e ∈ envelope (evaluationOrder (twoRaw c)) c :=
    (envelope_iff ..).2 ⟨0,(evaluationOrder _).zero_mem,e,(zero_add _).symm⟩
  have inner : scale c e ∈ evaluationOrder (twoRaw c) := by rwa [←two_unchanged c,equal]
  have red : reduce (c+1) (scale c e false)=reduce (c+1) (scale c e true) := two_tied c inner
  have zero : reduce (c+1) ((2:Base)^c)=0 := by simpa [scale,e] using red.symm
  have div := (reduce_zero_iff ..).mp zero
  have bad := (base_power_order _ _).mp div
  omega

#print axioms two_unchanged
#print axioms strict_envelope

end Paper7.CreationOrder
