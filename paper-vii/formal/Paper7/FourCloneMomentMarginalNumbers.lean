import Paper7.FourCloneMomentMarginalWork
import Paper7.FourCloneMomentIntegerMagnitude

/-! The rational ratio for a differentiated physical row has an exact
integer implementation. Both original marked sums and the ordinary
group baseline are obtained from bounded-degree word computations. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open NativeNetwork NativePackets NativeTiles ModeLabels FinitePrecision DenseIndexed Arithmetic
open scoped BigOperators Classical
set_option maxHeartbeats 65000
def fromThree (h Z u v:ℕ):ℕ:=let den:=h+1;(den*Z+h*v-h*u)/den
theorem quotient_three (h Z u v T:ℕ)
    (identity:-(T:ℚ)= -(Z:ℚ)+((h:ℚ)/(1+h))*((u:ℚ)-v)):
    fromThree h Z u v=T:=by
  have den:(1:ℚ)+(h:ℚ)≠0:=by positivity
  have eq_:((h+1)*Z+h*v:ℕ)=h*u+(h+1)*T:=by
    field_simp [den] at identity
    exact_mod_cast (by push_cast;linarith [identity]:(((h+1)*Z+h*v:ℕ):ℚ)=((h*u+(h+1)*T:ℕ):ℚ))
  change (((h+1)*Z+h*v)-h*u)/(h+1)=T;rw [eq_,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (g:Fin r) (sep:Routing.separate F)
  (miss:∀v,¬Routing.last_ F (CNF.pinWire G v)) (p:ℕ)
theorem digit_cap (e:CNF.Wire G):digitMoment G reg σ F O g e≤CNF.baseNat G reg σ F O g:=by
  rw [←sum_nat G reg σ F O g];apply Finset.sum_le_sum;intro x _
  cases read G reg σ F O g x e <;>simp
include miss in
theorem exact_digit (e:CNF.Wire G) (own:O.rg e.1=g) (height:CNF.baseNat G reg σ F O g<2^p):
    (mappedCode G reg σ F O g p e).val.val=digitMoment G reg σ F O g e:=by
  have step_:=congrArg (fun w:Word p=>w.val) (actual G reg σ F O g miss p e own)
  exact step_.trans ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt ((digit_cap G reg σ F O g e).trans_lt height)))
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.exact_digit
