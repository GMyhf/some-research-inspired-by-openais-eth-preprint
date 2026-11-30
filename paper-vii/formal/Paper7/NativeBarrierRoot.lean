import Paper7.NativeBarrierTable
import Paper7.NativeBarrierHost

/-! The original undeformed terminal of the same family is always a
unit at its creation precision and varies with an ordinary switch. -/
namespace Paper7.NativeBarrier
open NativeBarrierHost NativeBarrierSeats NativeNetwork CanonicalLift AlgebraCapacity SourceSeats Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {R K:Type} [CommRing R] [Field K] {h k r b:ℕ}
variable (γ:Word (k+1) r) (copies:Ports h↪Fin b)

def rootFactor (R:Type) [CommRing R] (h:ℕ) (switch:Ports h→Bool) (i:Ports h):R:=
  if switch i then 1+2*(1+(a h:R)*(2:R)^significance i) else 1

set_option maxHeartbeats 1600000 in
theorem original_factored (nil:(2:R)^precision h=0) (switch:Ports h→Bool):
    contraction (Netw γ copies switch (table R h))=∏i,rootFactor R h switch i:=by
  rw [NativeBarrierHost.original]
  simp_rw [creation_table h nil]
  calc
    _=∑x:Ports h→Bool,∏i:Ports h,
        ((1+(a h:R)*(if x i then (2:R)^significance i else 0))*(if x i then (if switch i then 2 else 0) else 1)):=by
      apply sum_congr
      · ext x;simp
      · intro x _;rw [prod_mul_distrib]
    _=∏i:Ports h,∑v:Bool,
        ((1+(a h:R)*(if v then (2:R)^significance i else 0))*(if v then (if switch i then 2 else 0) else 1)):=
      (Fintype.prod_sum (fun (i:Ports h) (v:Bool)=>
        (1+(a h:R)*(if v then (2:R)^significance i else 0))*(if v then (if switch i then 2 else 0) else 1))).symm
    _=_:=by
      apply prod_congr rfl
      intro i _
      cases e:switch i <;> simp [Fintype.univ_bool,rootFactor,e]
      ring

theorem original_residue (w:CoefficientWord R K (precision h)) (switch:Ports h→Bool):
    w.red (contraction (Netw γ copies switch (table R h)))=1:=by
  rw [original_factored γ copies w.truncates,map_prod]
  apply prod_eq_one
  intro i _
  cases e:switch i <;> simp [rootFactor,e,map_ofNat,coefficient_two w]

theorem original_unit (w:CoefficientWord R K (precision h)) (switch:Ports h→Bool):
    IsUnit (contraction (Netw γ copies switch (table R h))):=
  coefficient_detect w _ (by rw [original_residue γ copies w switch];exact one_ne_zero)

def singleSwitch (i:Ports h):Ports h→Bool:=fun j=>decide (j=i)

theorem all_zero (nil:(2:R)^precision h=0):
    contraction (Netw γ copies (fun _=>false) (table R h))=1:=by
  rw [original_factored γ copies nil]
  simp [rootFactor]

theorem single_switch (nil:(2:R)^precision h=0) (i:Ports h):
    contraction (Netw γ copies (singleSwitch i) (table R h))=
      1+2*(1+(a h:R)*(2:R)^significance i):=by
  rw [original_factored γ copies nil]
  simp only [rootFactor,singleSwitch,decide_eq_true_eq]
  exact Fintype.prod_ite_eq' i _

theorem original_nonconstant (w:CoefficientWord R K (precision h)) (large:0<h):
    ∃x y:Ports h→Bool,contraction (Netw γ copies x (table R h))≠contraction (Netw γ copies y (table R h)):=by
  let i:Ports h:=.inl ⟨0,large⟩
  refine ⟨singleSwitch i,(fun _=>false),?_⟩
  rw [single_switch γ copies w.truncates,all_zero γ copies w.truncates]
  change 1+2*(1+(a h:R)*(2:R)^0)≠1
  rw [pow_zero,mul_one]
  have unit:IsUnit (1+(a h:R)):=by
    apply coefficient_detect w
    have az:w.red (a h:R)=0:=by simp [a,map_ofNat,coefficient_two w]
    rw [map_add,map_one,az,add_zero]
    exact one_ne_zero
  have two:(2:R)≠0:=by
    have exp:1<precision h:=by unfold precision;omega
    simpa only [pow_one] using (coefficient_visible w 1).mpr exp
  intro no
  have zero:(2:R)*(1+(a h:R))=0:=by linear_combination no
  exact two (unit.mul_left_injective (by simpa only [zero_mul] using zero))

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.original_residue
#print axioms Paper7.NativeBarrier.original_nonconstant
