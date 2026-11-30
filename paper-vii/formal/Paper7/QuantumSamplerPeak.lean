import Paper7.QuantumSamplerCoins
import Paper7.QuantumSamplingCost

/-! On the actual n-by-t fair tapes, failure means exactly that a
visited output trial requested another bit. The bound uses only the
visited positive prefixes, including deterministic endpoint trials. -/
noncomputable section
namespace Paper7.QuantumSampler
open QuantumSurd QuantumDyadic Filter Topology
open scoped BigOperators
instance finiteBits (n:ℕ):Fintype (Bits n):=Nat.rec (motive:=fun n=>Fintype (Bits n)) (inferInstanceAs (Fintype Unit))
  (fun k ih=>@instFintypeProd Bool (Bits k) inferInstance ih) n
def success (F:Tree n) (t:ℕ):ℝ:=∑y:Bits n,massAt t F y
def failed (F:Tree n) (t:ℕ):ℕ:=((arrays t n).filter (fun w=>(sample F w).isNone)).length
theorem outcomes {A B:Type} [Fintype B] [DecidableEq B] (ws:List A) (f:A→Option B):
    (∑y:B,(ws.filter (fun w=>decide (f w=some y))).length)+(ws.filter (fun w=>(f w).isNone)).length=ws.length:=by
  induction ws with
  | nil=>simp
  | cons w ws ih=>
    cases hw:f w with
    | none=>simp [hw];omega
    | some b=>
      have len (y:B):((w::ws).filter (fun v=>decide (f v=some y))).length=
          (if y=b then 1 else 0)+(ws.filter (fun v=>decide (f v=some y))).length:=by
        by_cases h:y=b
        · subst y;simp [hw,Nat.add_comm]
        · simp [hw,h,Ne.symm h]
      rw [show ((w::ws).filter (fun v=>(f v).isNone)).length=(ws.filter (fun v=>(f v).isNone)).length by simp [hw]]
      simp_rw [len];rw [Finset.sum_add_distrib];simp [←ih,add_assoc,Nat.add_comm,add_left_comm]
theorem actual (F:Tree n) (t:ℕ):((failed F t:ℕ):ℝ)/(arrays t n).length=1-success F t:=by
  have cnt:(∑y:Bits n,reports F t y)+failed F t=(arrays t n).length:=outcomes _ (sample F)
  have realCount:(∑y:Bits n,(reports F t y:ℝ))+(failed F t:ℝ)=((arrays t n).length:ℝ):=by exact_mod_cast cnt
  have h:(0:ℝ)<(arrays t n).length:=by rw [array_count];positivity
  have d:((arrays t n).length:ℝ)=((2:ℝ)^t)^n:=by rw [array_count];norm_num
  unfold success;simp_rw [concrete,←d,div_eq_mul_inv];rw [←Finset.sum_mul]
  field_simp;linarith
theorem split_total (A B:Tree n) (t:ℕ):
    success (.split A B) t=share (add (total A) (total B)) (total A) t .zero*success A t+
      share (add (total A) (total B)) (total A) t .one*success B t:=by
  change (∑y:Bool×Bits n,massAt t (.split A B) y)=_
  rw [Fintype.sum_prod_type,Fintype.sum_bool];simp only [massAt,←Finset.mul_sum,success];ring
theorem tail (F:Tree n) (ok:Nonnegative F) (positive:0<value (total F)) (t:ℕ):
    (failed F t:ℝ)/(arrays t n).length≤min 1 ((n:ℝ)*(1/2:ℝ)^t):=by
  have one_bound:((failed F t:ℕ):ℝ)/(arrays t n).length≤1:=by
    apply div_le_one_of_le₀ _ (by positivity);exact_mod_cast List.length_filter_le _ _
  refine le_min one_bound ?_;clear one_bound;rw [actual]
  induction F with
  | leaf a=>change 1-(∑_:Unit,(1:ℝ))≤_;simp
  | @split n A B ih jh=>
    let P:=add (total A) (total B)
    have pp:0<value P:=positive;have a0:=root_nonneg A ok.1;have b0:=root_nonneg B ok.2
    have ptotal:value P=value (total A)+value (total B):=add_value ..
    let x:=share P (total A) t .zero;let y:=share P (total A) t .one;let z:=share P (total A) t .more
    have partition:x+y+z=1:=shares ..;have z0:0≤z:=positive_share ..;have x0:0≤x:=positive_share ..
    have y0:0≤y:=positive_share ..;have ztop:z≤(1/2:ℝ)^t:=excess _ _ pp t
    let u:ℝ:=n*(1/2:ℝ)^t
    have x_ :x*(1-success A t)≤x*u:=by
      by_cases p:0<value (total A)
      · exact mul_le_mul_of_nonneg_left (ih ok.1 p) x0
      · have e:value (total A)=0:=by linarith
        have h:x=0:=explicit_zero P (total A) pp e t;rw [h,zero_mul,zero_mul]
    have y_ :y*(1-success B t)≤y*u:=by
      by_cases p:0<value (total B)
      · exact mul_le_mul_of_nonneg_left (jh ok.2 p) y0
      · have e:value (total A)=value P:=by linarith
        have h:y=0:=explicit_one P (total A) pp e t;rw [h,zero_mul,zero_mul]
    have un:0≤u:=by dsimp [u];positivity
    rw [split_total];change 1-(x*success A t+y*success B t)≤_
    push_cast;change _≤((n:ℝ)+1)*(1/2:ℝ)^t
    have linear_:n*(1/2:ℝ)^t=u:=rfl
    nlinarith [mul_nonneg z0 un,congrArg (·*u) partition]
#print axioms actual
#print axioms tail
end Paper7.QuantumSampler
end
