import Paper7.GlobalTaylorDenominator
import Mathlib.Algebra.Algebra.Rat

/-! Characterize the finite expansions by their universal Taylor identities:
when all products of cap+1 input values vanish, the expanded sum, product
and reciprocal are exactly those of the arithmetic register. -/
noncomputable section
namespace Paper7.GlobalTaylor
variable {I S:Type} [CommRing S] [Algebra ℚ S]

def wordValue (x:I→S) (w:List I):S:=(w.map x).prod
def sumValue (x:I→S) (u:Terms I):S:=total u (fun a=>algebraMap ℚ S a.2*wordValue x a.1)
def jetValue (x:I→S) (a:Jet I):S:=algebraMap ℚ S a.origin+sumValue x a.tail
def Vanishes (cap:ℕ) (x:I→S):Prop:=∀w:List I,cap<w.length→wordValue x w=0

theorem value_add (x:I→S) (u v:Terms I):sumValue x (u++v)=sumValue x u+sumValue x v:=total_append ..
theorem value_scale (x:I→S) (c:ℚ) (u:Terms I):sumValue x (scale c u)=algebraMap ℚ S c*sumValue x u:=by
  change total (u.map _) _=_;rw [total_map]
  change total u (fun a=>algebraMap ℚ S (c*a.2)*wordValue x a.1)=_
  simp_rw [map_mul,mul_assoc];exact total_left ..
theorem value_times (x:I→S) (u v:Terms I):sumValue x (times u v)=sumValue x u*sumValue x v:=by
  apply total_times;intro a b;simp only [join,wordValue,List.map_append,List.prod_append,map_mul];ring

theorem value_pw (x:I→S) (u:Terms I) (j:ℕ):sumValue x (pw u j)=(sumValue x u)^j:=by
  induction j with
  | zero=>simp [pw,unit,sumValue,total,wordValue]
  | succ j ih=>rw [pw,value_times,ih,pow_succ']

theorem value_trim {cap:ℕ} (x:I→S) (nil_:Vanishes cap x) (u:Terms I):sumValue x (trim cap u)=sumValue x u:=by
  induction u with
  | nil=>rfl
  | cons a u ih=>
    by_cases h:a.1.length≤cap
    · change sumValue x (List.filter _ (a::u))=algebraMap ℚ S a.2*wordValue x a.1+sumValue x u
      simp only [List.filter_cons,decide_eq_true_eq,if_pos h];exact congrArg (_+·) ih
    · change sumValue x (List.filter _ (a::u))=algebraMap ℚ S a.2*wordValue x a.1+sumValue x u
      simp only [List.filter_cons,decide_eq_true_eq,if_neg h,nil_ a.1 (by omega),mul_zero,zero_add];exact ih

theorem value_zero {cap:ℕ} (x:I→S) (nil_:Vanishes cap x) (u:Terms I) (high:Order (cap+1) u):sumValue x u=0:=by
  induction u with
  | nil=>rfl
  | cons a u ih=>
    change algebraMap ℚ S a.2*wordValue x a.1+sumValue x u=0
    rw [nil_ _ (high a (by simp)),ih (fun b hb=>high b (by simp [hb])),mul_zero,zero_add]

theorem jet_mul {cap:ℕ} (x:I→S) (nil_:Vanishes cap x) (a b:Jet I):jetValue x (mulJet cap a b)=jetValue x a*jetValue x b:=by
  simp only [jetValue,mulJet,map_mul,value_add,value_scale,value_trim x nil_,value_times];ring

theorem jet_inv {cap:ℕ} (x:I→S) (nil_:Vanishes cap x) (a:Jet I) (legal_:a.origin≠0) (pos:Order 1 a.tail):
    jetValue x a*jetValue x (invJet cap a)=1:=by
  let b:=a.origin⁻¹
  let u:=sumValue x a.tail
  let t:=-(algebraMap ℚ S b)*u
  have cancel:algebraMap ℚ S a.origin*algebraMap ℚ S b=1:=by rw [←map_mul,show a.origin*b=1 from mul_inv_cancel₀ legal_,map_one]
  have recurrence (j:ℕ):sumValue x (geo b a.tail (j+1))=sumValue x (geo b a.tail j)+algebraMap ℚ S b*t^(j+1):=by
    rw [geo,value_add,value_scale,value_pw,map_mul,map_pow,map_neg];simp only [t,mul_pow,u];ring
  have geo_ (j:ℕ):(algebraMap ℚ S a.origin+u)*(algebraMap ℚ S b+sumValue x (geo b a.tail j))=1-t^(j+1):=by
    induction j with
    | zero=>simp only [geo,sumValue,total,List.map_nil,List.sum_nil,add_zero,t,add_mul,cancel];ring
    | succ j ih=>
      rw [recurrence,pow_succ t (j+1)]
      calc
        _=(algebraMap ℚ S a.origin+u)*(algebraMap ℚ S b+sumValue x (geo b a.tail j))+
          (algebraMap ℚ S a.origin*algebraMap ℚ S b+u*algebraMap ℚ S b)*t^(j+1):=by ring
        _=_:=by rw [ih,cancel];dsimp only [t];ring
  have power:u^(cap+1)=0:=(value_pw x a.tail (cap+1)).symm.trans (value_zero x nil_ _ (order_pw pos (cap+1)))
  have last:t^(cap+1)=0:=by rw [show t=(-(algebraMap ℚ S b))*u from rfl,mul_pow,power,mul_zero]
  change (algebraMap ℚ S a.origin+u)*(algebraMap ℚ S b+sumValue x (trim cap (geo b a.tail cap)))=_
  rw [value_trim x nil_,geo_,last,sub_zero]

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.jet_inv
